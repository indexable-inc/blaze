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
 *   2. ALL 29 real unmodified `origin/main` Blaze crates compiled by `mblaze`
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
 *        - blaze-bitflags    (linked macro-only crate TU)
 *        - blaze-query       (linked macro-only crate TU)
 *        - blaze-own         (xxh64 + HostPath rooted/file_name/extension)
 *        - blaze-hex         (encode_into/decode_into/u32/u64 + blake3 cross-crate)
 *        - blaze-base64      (RFC 4648 Alphabet + Engine encode/decode round-trip)
 *        - blaze-zstd        (RFC 8878 frame_content_size valid + corrupt rejection)
 *        - blaze-deflate     (RFC 1950 Adler-32 + RFC 1952 CRC-32 one-shot & stream)
 *        - blaze-glob        (PathPattern ** + POSIX [[:alpha:]] + char ranges)
 *        - blaze-radix       (order-preserving signed_32/64 + pack_32)
 *        - blaze-paths       (ConstPath::new / join / parent / file_name / len)
 *        - blaze-spin        (SpinWait 16-round backoff on POSIX sched_yield)
 *        - blaze-data        (Int::from_i64/from_u64 + Kind::name + TypeTag)
 *        - blaze-semver      (Cursor major.minor.patch parse + pre-release Ord)
 *        - blaze-queue       (linked crate anchor + live lock-free ArrayQueue FIFO)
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
 * External C99 ABI declarations for ALL 29 linked real Blaze crate .o files
 * ========================================================================= */

/* ---- Shared Option<usize> / Option<u64> / Option<i64> layouts ---- */
typedef struct Option__usize {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            size_t _0;
        } Some;
    } data;
} Option__usize;

typedef struct Option__u64 {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            uint64_t _0;
        } Some;
    } data;
} Option__u64;

typedef struct Option__i64 {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            int64_t _0;
        } Some;
    } data;
} Option__i64;

/* ---- 1. blaze-blake3 ---- */
typedef struct engine__IsaKind {
    uint32_t tag;
} engine__IsaKind;

typedef struct engine__Isa {
    engine__IsaKind kind;
} engine__Isa;

typedef struct engine__Single {
    uint32_t tag;
} engine__Single;

typedef struct engine__Degree {
    uint32_t tag;
} engine__Degree;

typedef struct engine__Pair {
    uint32_t tag;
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
    struct { uint8_t tag; } feed;
    uint32_t flags;
} ChunkState;

typedef struct CvStack {
    uint32_t tag;
    union {
        struct {
            uint8_t len;
            uint32_t cvs[55][8];
        } Active;
    } data;
} CvStack;
typedef struct Hasher {
    engine__Engine engine;
    uint32_t key[8];
    ChunkState chunk;
    CvStack stack;
} Hasher;

extern void blaze_blake3__mb_fn_hash(uint8_t (*_mb_sret)[32], MbSliceConst_u8 input);
extern Hasher blaze_blake3__Hasher__new(void);
extern Hasher *blaze_blake3__Hasher__update(Hasher *self, MbSliceConst_u8 input);
extern void blaze_blake3__Hasher__finalize(uint8_t (*_mb_sret)[32], const Hasher *self);

/* ---- 2. blaze-sha256 ---- */
typedef struct Sha256 {
    uint32_t state[8];
    uint8_t pending[64];
    size_t pending_len;
    uint64_t len;
} Sha256;

extern void blaze_sha256__mb_fn_digest(uint8_t (*_mb_sret)[32], MbSliceConst_u8 bytes);
extern void blaze_sha256__mb_fn_hmac(uint8_t (*_mb_sret)[32], MbSliceConst_u8 key, MbSliceConst_u8 message);
extern Sha256 blaze_sha256__Sha256__new(void);
extern Sha256 *blaze_sha256__Sha256__update(Sha256 *self, MbSliceConst_u8 bytes);
extern void blaze_sha256__Sha256__finish(uint8_t (*_mb_sret)[32], const Sha256 *self);

/* ---- 3. blaze-sha1 (per-crate prefixed by emit_c99.c, zero -D hacks) ---- */
extern void blaze_sha1__mb_fn_digest(uint8_t (*_mb_sret)[20], MbSliceConst_u8 bytes);
extern void blaze_sha1__mb_fn_hmac(uint8_t (*_mb_sret)[20], MbSliceConst_u8 key, MbSliceConst_u8 message);

/* ---- 4. blaze-sfi-verify ---- */
typedef struct SfiVerifyPolicy {
    uint32_t tag;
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
        struct { size_t index; uint32_t word; } InvalidSpUpdate;
        struct { size_t index; uint32_t word; } FrameTooLarge;
        struct { size_t index; uint32_t word; } StackAccessOutOfBounds;
        struct { size_t index; uint32_t word; uint16_t slot; } HostcallSlotOutOfBounds;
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

extern Result__VerifiedAarch64Blob__SfiVerifyError blaze_sfi_verify__mb_fn_verify_aarch64_blob(
    MbSliceConst_u32 words,
    SfiVerifyPolicy policy
);
extern size_t blaze_sfi_verify__VerifiedAarch64Blob__len(const VerifiedAarch64Blob *self);
extern size_t blaze_sfi_verify__SfiVerifyError__word_index(const SfiVerifyError *self);
extern uint32_t blaze_sfi_verify__SfiVerifyError__word(const SfiVerifyError *self);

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

extern MbTuple2__arr10_u8__usize blaze_leb128__mb_fn_encode_u64(uint64_t value);
extern Result__usize__LebError blaze_leb128__mb_fn_put_u64(MbSlice_u8 place, uint64_t value);
extern void blaze_leb128__mb_fn_padded_u32(uint8_t (*_mb_sret)[5], uint32_t value);
extern Result__MbTuple2__u64__usize__LebError blaze_leb128__mb_fn_decode_u64(MbSliceConst_u8 rest);

/* ---- 6. rustc_lexer ---- */
typedef struct DocStyle {
    uint32_t tag;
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
} FrontmatterAllowed;

typedef struct Cursor {
    size_t len_remaining;
    MbChars chars;
    FrontmatterAllowed frontmatter_allowed;
    size_t oversized;
} Cursor;

extern bool rustc_lexer__mb_fn_is_ident(MbStrSlice string);
extern Option__usize rustc_lexer__mb_fn_strip_shebang(MbStrSlice input);
extern Cursor rustc_lexer__Cursor__new(MbStrSlice input, FrontmatterAllowed frontmatter_allowed);
extern Token rustc_lexer__Cursor__advance_token(Cursor *self);

/* ---- 7. blaze-unicode ---- */
extern bool blaze_unicode__mb_fn_is_xid_start(uint32_t c);
extern bool blaze_unicode__mb_fn_is_xid_continue(uint32_t c);
extern bool blaze_unicode__mb_fn_is_emoji(uint32_t c);
extern size_t blaze_unicode__mb_fn_width__str_width(MbStrSlice s);
extern bool blaze_unicode__mb_fn_nfd__eq_canonical(MbStrSlice a, MbStrSlice b);

/* ---- 8. blaze-memchr ---- */
extern Option__usize blaze_memchr__mb_fn_memchr(uint8_t needle, MbSliceConst_u8 haystack);
extern Option__usize blaze_memchr__mb_fn_memchr2(uint8_t a, uint8_t b, MbSliceConst_u8 haystack);
extern Option__usize blaze_memchr__mb_fn_memrchr(uint8_t needle, MbSliceConst_u8 haystack);
extern Option__usize blaze_memchr__mb_fn_memmem__find(MbSliceConst_u8 haystack, MbSliceConst_u8 needle);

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

extern uint8_t blaze_int__Cast__u64__u8__saturate(uint64_t x);
extern Result__u16__Narrowed blaze_int__Cast__u64__u16__narrow(uint64_t x);

/* ---- 10. blaze-fixed ---- */
typedef struct PhantomData__fnptr_ref_unit {
    uint8_t _unused;
} PhantomData__fnptr_ref_unit;

typedef struct brand__Brand {
    PhantomData__fnptr_ref_unit _0;
} brand__Brand;

extern brand__Brand blaze_fixed__brand__Brand__of_arena_borrow(void);

/* ---- 11. blaze-text-size ---- */
typedef struct TextSize {
    uint32_t raw;
} TextSize;

typedef struct TextRange {
    TextSize start;
    TextSize end;
} TextRange;

extern TextSize blaze_text_size__TextSize__new(uint32_t raw);
extern TextRange blaze_text_size__TextRange__new(TextSize start, TextSize end);
extern TextSize blaze_text_size__TextRange__len(TextRange self);

/* ---- 12. blaze-rng ---- */
typedef struct rng__SplitMix64 {
    uint64_t _0;
} rng__SplitMix64;

extern rng__SplitMix64 blaze_rng__rng__SplitMix64__new(uint64_t seed);
extern uint64_t blaze_rng__rng__SplitMix64__next_u64(rng__SplitMix64 *self);
extern void blaze_rng__rng__SplitMix64__fill(rng__SplitMix64 *self, MbSlice_u8 out);

/* ---- 13. blaze-phf (per-crate prefixed by emit_c99.c, zero -D hacks) ---- */
extern size_t blaze_phf__mb_fn_slots(size_t keys);
extern size_t blaze_phf__mb_fn_buckets(size_t keys);
extern uint64_t blaze_phf__mb_fn_name_hash(MbSliceConst_u8 bytes);
extern uint64_t blaze_phf__mb_fn_hash(MbSliceConst_u8 bytes, uint64_t seed);

/* ---- 14. blaze-sniff ---- */
typedef struct FileCategory {
    uint32_t tag;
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

extern SniffResult blaze_sniff__mb_fn_sniff_file(MbStrSlice name, MbSliceConst_u8 head);

/* ---- 15. edition ---- */
typedef struct Edition {
    uint8_t tag;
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

extern Result__Edition__ParseEditionError edition__Edition__from_str(MbStrSlice s);
extern size_t edition__Edition__number(const Edition *self);
extern bool edition__Edition__at_least_2024(Edition self);

/* ---- 16 & 17. blaze-bitflags & blaze-query (linked macro-only crate TUs) ---- */

/* ---- 18. blaze-own ---- */
typedef struct os_str__OsStr {
    MbSliceConst_u8 bytes;
} os_str__OsStr;

typedef struct os_str__HostPath {
    os_str__OsStr text;
} os_str__HostPath;

typedef struct Option__ref_os_str__OsStr {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { os_str__OsStr _0; } Some;
    } data;
} Option__ref_os_str__OsStr;

extern uint64_t blaze_own__mb_fn_xxhash__xxh64(MbSliceConst_u8 bytes, uint64_t seed);
extern os_str__HostPath blaze_own__os_str__HostPath__from_text(MbStrSlice text);
extern bool blaze_own__os_str__HostPath__is_rooted(os_str__HostPath self);
extern Option__ref_os_str__OsStr blaze_own__os_str__HostPath__file_name(os_str__HostPath self);
extern Option__ref_os_str__OsStr blaze_own__os_str__HostPath__extension(os_str__HostPath self);

/* ---- 19. blaze-hex ---- */
typedef struct OutputTooSmall {
    size_t need;
    size_t have;
} OutputTooSmall;

typedef struct Result__str__OutputTooSmall {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { MbStrSlice _0; } Ok;
        struct { OutputTooSmall _0; } Err;
    } data;
} Result__str__OutputTooSmall;

typedef struct HexDecodeError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { size_t len; } OddLength;
        struct { size_t expected; size_t actual; } Length;
        struct { size_t at; uint8_t byte; } NotADigit;
        struct { OutputTooSmall _0; } OutputTooSmall;
    } data;
} HexDecodeError;

typedef struct HexResult__usize__DecodeError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { size_t _0; } Ok;
        struct { HexDecodeError _0; } Err;
    } data;
} HexResult__usize__DecodeError;

typedef struct HexResult__u64__DecodeError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { uint64_t _0; } Ok;
        struct { HexDecodeError _0; } Err;
    } data;
} HexResult__u64__DecodeError;

extern Option__u8 blaze_hex__mb_fn_nibble(uint8_t byte);
extern Option__usize blaze_hex__mb_fn_encoded_len(size_t len);
extern Result__str__OutputTooSmall blaze_hex__mb_fn_encode_into(MbSliceConst_u8 bytes, MbSlice_u8 out);
extern void blaze_hex__mb_fn_encode_u32(uint8_t (*_mb_sret)[8], uint32_t value);
extern void blaze_hex__mb_fn_encode_u64(uint8_t (*_mb_sret)[16], uint64_t value);
extern HexResult__u64__DecodeError blaze_hex__mb_fn_decode_u64(MbSliceConst_u8 text);
extern HexResult__usize__DecodeError blaze_hex__mb_fn_decode_into(MbSliceConst_u8 text, MbSlice_u8 out);

/* ---- 20. blaze-base64 ---- */
typedef struct Alphabet {
    uint8_t symbols[64];
    uint8_t values[256];
} Alphabet;

typedef struct Padding {
    uint32_t tag;
} Padding;

typedef struct Engine {
    const Alphabet *alphabet;
    Padding padding;
} Engine;

typedef struct Result__usize__OutputTooSmall {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { size_t _0; } Ok;
        struct { OutputTooSmall _0; } Err;
    } data;
} Result__usize__OutputTooSmall;

typedef struct Base64DecodeError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { size_t at; uint8_t byte; } NotASymbol;
        struct { size_t len; } Length;
        struct { size_t at; } Padding;
        struct { size_t at; } TrailingBits;
        struct { OutputTooSmall _0; } OutputTooSmall;
    } data;
} Base64DecodeError;

typedef struct Base64Result__usize__DecodeError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { size_t _0; } Ok;
        struct { Base64DecodeError _0; } Err;
    } data;
} Base64Result__usize__DecodeError;

extern Alphabet blaze_base64__Alphabet__new(const uint8_t (*symbols)[64]);
extern Engine blaze_base64__Engine__new(const Alphabet *alphabet, Padding padding);
extern Result__usize__OutputTooSmall blaze_base64__Engine__encode_into(const Engine *self, MbSliceConst_u8 input, MbSlice_u8 out);
extern Base64Result__usize__DecodeError blaze_base64__Engine__decode_into(const Engine *self, MbSliceConst_u8 input, MbSlice_u8 out);

/* ---- 21. blaze-zstd ---- */
typedef struct blaze_own__error__AllocFailure {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { MbStrSlice what; size_t len; size_t additional; } CapacityOverflow;
        struct { MbStrSlice what; MbLayout layout; } Refused;
    } data;
} blaze_own__error__AllocFailure;

typedef struct ZstdError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { uint32_t dict_id; } UnsupportedDictionary;
        struct { uint64_t window_bytes; size_t limit; } WindowTooLarge;
        struct { size_t limit; } OutputTooLarge;
        struct { size_t limit; } TooManyFrames;
        struct { size_t size; } BlockTooLarge;
        struct { size_t offset; size_t available; } BadOffset;
        struct { uint64_t expected; size_t actual; } ContentSizeMismatch;
        struct { uint32_t expected; uint32_t actual; } ChecksumMismatch;
        struct { blaze_own__error__AllocFailure _0; } Alloc;
    } data;
} ZstdError;

typedef struct Result__Option__u64__ZstdError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { Option__u64 _0; } Ok;
        struct { ZstdError _0; } Err;
    } data;
} Result__Option__u64__ZstdError;

extern Result__Option__u64__ZstdError blaze_zstd__mb_fn_frame_content_size(MbSliceConst_u8 input);

/* ---- 22. blaze-deflate ---- */
typedef struct checksum__Adler32 {
    uint32_t a;
    uint32_t b;
} checksum__Adler32;

typedef struct checksum__Crc32 {
    uint32_t state;
} checksum__Crc32;

extern uint32_t blaze_deflate__mb_fn_checksum__adler32(MbSliceConst_u8 bytes);
extern uint32_t blaze_deflate__mb_fn_checksum__crc32(MbSliceConst_u8 bytes);
extern checksum__Adler32 blaze_deflate__checksum__Adler32__new(void);
extern void blaze_deflate__checksum__Adler32__update(checksum__Adler32 *self, MbSliceConst_u8 bytes);
extern uint32_t blaze_deflate__checksum__Adler32__finish(const checksum__Adler32 *self);
extern checksum__Crc32 blaze_deflate__checksum__Crc32__new(void);
extern void blaze_deflate__checksum__Crc32__update(checksum__Crc32 *self, MbSliceConst_u8 bytes);
extern uint32_t blaze_deflate__checksum__Crc32__finish(const checksum__Crc32 *self);

/* ---- 23. blaze-glob ---- */
typedef struct path__PathPattern {
    MbStrSlice text;
} path__PathPattern;

typedef struct path__PathPatternError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { size_t at; } UnclosedClass;
        struct { size_t at; } UnknownClass;
        struct { size_t at; } TrailingEscape;
        struct { size_t at; } SlashInToken;
    } data;
} path__PathPatternError;

typedef struct Result__path__PathPattern__path__PathPatternError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { path__PathPattern _0; } Ok;
        struct { path__PathPatternError _0; } Err;
    } data;
} Result__path__PathPattern__path__PathPatternError;

extern Result__path__PathPattern__path__PathPatternError blaze_glob__path__PathPattern__new(MbStrSlice text);
extern bool blaze_glob__path__PathPattern__is_literal(path__PathPattern self);
extern bool blaze_glob__path__PathPattern__matches(path__PathPattern self, MbStrSlice path);

/* ---- 24. blaze-radix ---- */
extern uint32_t blaze_radix__mb_fn_signed_32(int32_t value);
extern uint64_t blaze_radix__mb_fn_signed_64(int64_t value);
extern uint64_t blaze_radix__mb_fn_pack_32(uint32_t high, uint32_t low);

/* ---- 25. blaze-paths ---- */
typedef struct ConstPath {
    uint8_t buf[96];
    size_t len;
} ConstPath;

typedef struct Option__ConstPath {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { ConstPath _0; } Some;
    } data;
} Option__ConstPath;

extern ConstPath blaze_paths__ConstPath__new(MbStrSlice raw);
extern MbStrSlice blaze_paths__ConstPath__as_str(const ConstPath *self);
extern ConstPath blaze_paths__ConstPath__join(const ConstPath *self, MbStrSlice seg);
extern Option__ConstPath blaze_paths__ConstPath__parent(const ConstPath *self);
extern MbStrSlice blaze_paths__ConstPath__file_name(const ConstPath *self);
extern size_t blaze_paths__ConstPath__len(const ConstPath *self);

/* ---- 26. blaze-spin ---- */
typedef struct SpinWait {
    uint32_t round;
} SpinWait;

extern SpinWait blaze_spin__SpinWait__new(void);
extern bool blaze_spin__SpinWait__spin(SpinWait *self);

/* ---- 27. blaze-data ---- */
typedef struct value__Repr {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { uint64_t _0; } NonNegative;
        struct { int64_t _0; } Negative;
    } data;
} value__Repr;

typedef struct value__Int {
    value__Repr _0;
} value__Int;

typedef struct value__Kind {
    uint32_t tag;
} value__Kind;

typedef struct reflect__TypeTag {
    uint8_t tag;
} reflect__TypeTag;

extern value__Int blaze_data__value__Int__from_u64(uint64_t n);
extern value__Int blaze_data__value__Int__from_i64(int64_t n);
extern Option__u64 blaze_data__value__Int__as_u64(value__Int self);
extern Option__i64 blaze_data__value__Int__as_i64(value__Int self);
extern bool blaze_data__value__Int__is_negative(value__Int self);
extern MbStrSlice blaze_data__value__Kind__name(value__Kind self);
extern reflect__TypeTag blaze_data__reflect__TypeTag__from_tag_str(MbStrSlice s);
extern MbStrSlice blaze_data__reflect__TypeTag__as_str(reflect__TypeTag self);
extern bool blaze_data__reflect__TypeTag__is_primitive(reflect__TypeTag self);

/* ---- 28. blaze-semver ---- */
typedef struct SemverLimits {
    size_t most_len;
    size_t most_comparators;
} SemverLimits;

typedef struct SemverCursor {
    MbStrSlice text;
    size_t at;
} SemverCursor;

typedef struct SemverPart {
    uint32_t tag;
} SemverPart;

typedef struct SemverWhat {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { uint32_t _0; } Unexpected;
        struct { size_t most; } TooManyComparators;
        struct { size_t len; size_t most; } TooLong;
        struct { uint32_t _0; } ExpectedComma;
    } data;
} SemverWhat;

typedef struct SemverError {
    size_t at;
    SemverPart part;
    SemverWhat what;
} SemverError;

typedef struct Result__SemverCursor__SemverError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { SemverCursor _0; } Ok;
        struct { SemverError _0; } Err;
    } data;
} Result__SemverCursor__SemverError;

typedef struct Result__u64__SemverError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { uint64_t _0; } Ok;
        struct { SemverError _0; } Err;
    } data;
} Result__u64__SemverError;

extern Result__SemverCursor__SemverError blaze_semver__Cursor__new(MbStrSlice text, SemverLimits limits);
extern bool blaze_semver__Cursor__eat(SemverCursor *self, uint8_t byte);
extern Result__u64__SemverError blaze_semver__Cursor__number(SemverCursor *self, SemverPart part);
typedef struct SemverLong {
    size_t start;
    size_t end;
    Option__usize digits;
} SemverLong;
typedef struct SemverLongSlice {
    const SemverLong *ptr;
    size_t len;
} SemverLongSlice;
extern MbOrdering blaze_semver__mb_fn_ident__cmp_pre_text(MbStrSlice a, MbStrSlice b, SemverLongSlice indexed);

/* ---- 29. blaze-queue (monomorphized lock-free ArrayQueue FIFO) ---- */
extern uint64_t mb_fn_c3_array_queue_fifo_test(void);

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
        rng__SplitMix64 rng = blaze_rng__rng__SplitMix64__new(UINT64_C(0));
        uint64_t r0 = blaze_rng__rng__SplitMix64__next_u64(&rng);
        uint64_t r1 = blaze_rng__rng__SplitMix64__next_u64(&rng);
        uint8_t payload[2500];
        Hasher h;
        MbSimd_u8_16 lo_a;
        MbSimd_u8_16 lo_b;
        MbSimd_u8_16 hi_a;
        MbSimd_u8_16 hi_b;

        CHECK(r0 == UINT64_C(0xe220a8397b1dcdaf));
        CHECK(r1 == UINT64_C(0x6e789e6aa1b965f4));
        blaze_rng__rng__SplitMix64__fill(&rng, make_bytes_mut(payload, sizeof(payload)));

        /* 2. blaze-blake3: official empty / "abc" vectors + multi-chunk streaming Hasher */
        blaze_blake3__mb_fn_hash(&b3_empty, make_bytes((const uint8_t *)"", 0u));
        CHECK(b3_empty[0] == 0xafu && b3_empty[1] == 0x13u && b3_empty[2] == 0x49u &&
              b3_empty[3] == 0xb9u && b3_empty[30] == 0x32u && b3_empty[31] == 0x62u);

        blaze_blake3__mb_fn_hash(&b3_abc, make_bytes((const uint8_t *)"abc", 3u));
        CHECK(b3_abc[0] == 0x64u && b3_abc[1] == 0x37u && b3_abc[2] == 0xb3u &&
              b3_abc[3] == 0xacu && b3_abc[30] == 0x9du && b3_abc[31] == 0x85u);

        /* Cross-crate: hash the SplitMix64-generated 2500B payload one-shot & streaming */
        blaze_blake3__mb_fn_hash(&b3_oneshot, make_bytes(payload, sizeof(payload)));
        h = blaze_blake3__Hasher__new();
        (void)blaze_blake3__Hasher__update(&h, make_bytes(payload, 777u));
        (void)blaze_blake3__Hasher__update(&h, make_bytes(payload + 777u, 1023u));
        (void)blaze_blake3__Hasher__update(&h, make_bytes(payload + 1800u, 700u));
        blaze_blake3__Hasher__finalize(&b3_stream, &h);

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
        blaze_sha256__mb_fn_digest(&s256_empty, make_bytes((const uint8_t *)"", 0u));
        CHECK(s256_empty[0] == 0xe3u && s256_empty[1] == 0xb0u && s256_empty[2] == 0xc4u &&
              s256_empty[3] == 0x42u && s256_empty[30] == 0xb8u && s256_empty[31] == 0x55u);

        blaze_sha256__mb_fn_digest(&s256_abc, make_bytes((const uint8_t *)"abc", 3u));
        CHECK(s256_abc[0] == 0xbau && s256_abc[1] == 0x78u && s256_abc[2] == 0x16u &&
              s256_abc[3] == 0xbfu && s256_abc[30] == 0x15u && s256_abc[31] == 0xadu);

        st = blaze_sha256__Sha256__new();
        (void)blaze_sha256__Sha256__update(&st, make_bytes((const uint8_t *)"abcdbcdecdefdefgefghfghighij", 28u));
        (void)blaze_sha256__Sha256__update(&st, make_bytes((const uint8_t *)"hijkijkljklmklmnlmnomnopnopq", 28u));
        blaze_sha256__Sha256__finish(&s256_stream, &st);
        CHECK(s256_stream[0] == 0x24u && s256_stream[1] == 0x8du && s256_stream[2] == 0x6au &&
              s256_stream[3] == 0x61u && s256_stream[30] == 0x06u && s256_stream[31] == 0xc1u);

        blaze_sha256__mb_fn_hmac(&hmac_out,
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

        v_ok = blaze_sfi_verify__mb_fn_verify_aarch64_blob(make_u32s(ok_blob, 2u), basic);
        CHECK(v_ok.tag == 0u);
        CHECK(blaze_sfi_verify__VerifiedAarch64Blob__len(&v_ok.data.Ok._0) == 2u);

        v_bad = blaze_sfi_verify__mb_fn_verify_aarch64_blob(make_u32s(bad_blob, 2u), basic);
        CHECK(v_bad.tag == 1u);
        CHECK(blaze_sfi_verify__SfiVerifyError__word_index(&v_bad.data.Err._0) == 0u);
        CHECK(blaze_sfi_verify__SfiVerifyError__word(&v_bad.data.Err._0) == 0xD4000001u);
    }

    /* 6. blaze-leb128: DWARF 624485, u64::MAX, and padded_u32 round-trips */
    {
        uint8_t lbuf[16];
        uint8_t pad[5];
        Result__usize__LebError put_res;
        Result__MbTuple2__u64__usize__LebError dec_res;
        MbTuple2__arr10_u8__usize enc_max;

        memset(lbuf, 0, sizeof(lbuf));
        put_res = blaze_leb128__mb_fn_put_u64(make_bytes_mut(lbuf, sizeof(lbuf)), UINT64_C(624485));
        CHECK(put_res.tag == 0u && put_res.data.Ok._0 == 3u);
        CHECK(lbuf[0] == 0xE5u && lbuf[1] == 0x8Eu && lbuf[2] == 0x26u);

        dec_res = blaze_leb128__mb_fn_decode_u64(make_bytes(lbuf, sizeof(lbuf)));
        CHECK(dec_res.tag == 0u);
        CHECK(dec_res.data.Ok._0._0 == UINT64_C(624485));
        CHECK(dec_res.data.Ok._0._1 == 3u);

        enc_max = blaze_leb128__mb_fn_encode_u64(UINT64_MAX);
        CHECK(enc_max._1 == 10u);
        dec_res = blaze_leb128__mb_fn_decode_u64(make_bytes(enc_max._0, enc_max._1));
        CHECK(dec_res.tag == 0u && dec_res.data.Ok._0._0 == UINT64_MAX && dec_res.data.Ok._0._1 == 10u);

        blaze_leb128__mb_fn_padded_u32(&pad, 42u);
        dec_res = blaze_leb128__mb_fn_decode_u64(make_bytes(pad, sizeof(pad)));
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
        CHECK(rustc_lexer__mb_fn_is_ident(make_str("hello_world")));
        CHECK(!rustc_lexer__mb_fn_is_ident(make_str("123bad")));
        CHECK(rustc_lexer__mb_fn_is_ident(make_str("\xCE\xB1\xCE\xB2\xCE\xB3"))); /* "αβγ" via blaze-unicode */

        shebang = rustc_lexer__mb_fn_strip_shebang(make_str("#!/usr/bin/env blaze\nfn main() {}"));
        CHECK(shebang.tag == 1u && shebang.data.Some._0 == 20u);

        memset(&fm_no, 0, sizeof(fm_no));
        fm_no.tag = 1u; /* FrontmatterAllowed::No */
        cursor = rustc_lexer__Cursor__new(src_slice, fm_no);
        CHECK(cursor.oversized == 0u);
        for (;;) {
            Token tok = rustc_lexer__Cursor__advance_token(&cursor);
            if (tok.kind.tag == 42u) { /* TokenKind::Eof */
                break;
            }
            CHECK(tok.len != 0u && (size_t)tok.len <= src_slice.len - tok_bytes);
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
        CHECK(blaze_unicode__mb_fn_is_xid_start(0x03B1u)); /* 'α' */
        CHECK(!blaze_unicode__mb_fn_is_xid_start((uint32_t)'9'));
        CHECK(blaze_unicode__mb_fn_is_xid_continue((uint32_t)'9'));
        CHECK(blaze_unicode__mb_fn_is_emoji(0x1F600u)); /* '😀' */
        CHECK(blaze_unicode__mb_fn_width__str_width(make_str("hello\xE4\xB8\x96\xE7\x95\x8C")) == 9u); /* "hello世界" */
        CHECK(blaze_unicode__mb_fn_nfd__eq_canonical(make_str("e\xCC\x81"), make_str("\xC3\xA9")));

        /* blaze-memchr searching the same MbString bytes */
        found = blaze_memchr__mb_fn_memchr((uint8_t)'x', src_bytes);
        CHECK(found.tag == 1u && found.data.Some._0 == 16u);
        found = blaze_memchr__mb_fn_memchr2((uint8_t)';', (uint8_t)'=', src_bytes);
        CHECK(found.tag == 1u && found.data.Some._0 == 18u);
        found = blaze_memchr__mb_fn_memrchr((uint8_t)'}', src_bytes);
        CHECK(found.tag == 1u && found.data.Some._0 == src_bytes.len - 1u);
        found = blaze_memchr__mb_fn_memmem__find(src_bytes, make_bytes((const uint8_t *)"0x2a_u32", 8u));
        CHECK(found.tag == 1u && found.data.Some._0 == 20u);

        mb_string_free(&src);
    }

    /* 10. blaze-int: checked narrowing & saturation */
    {
        Result__u16__Narrowed ok_n = blaze_int__Cast__u64__u16__narrow(UINT64_C(42));
        Result__u16__Narrowed err_n = blaze_int__Cast__u64__u16__narrow(UINT64_C(70000));
        CHECK(ok_n.tag == 0u && ok_n.data.Ok._0 == 42u);
        CHECK(err_n.tag == 1u);
        CHECK(blaze_int__Cast__u64__u8__saturate(UINT64_C(999)) == 255u);
    }

    /* 11. blaze-fixed: Brand arena borrow */
    {
        brand__Brand b = blaze_fixed__brand__Brand__of_arena_borrow();
        (void)b;
    }

    /* 12. blaze-text-size: TextSize / TextRange arithmetic */
    {
        TextSize start = blaze_text_size__TextSize__new(6u);
        TextSize end = blaze_text_size__TextSize__new(11u);
        TextRange rng = blaze_text_size__TextRange__new(start, end);
        TextSize len = blaze_text_size__TextRange__len(rng);
        CHECK(len.raw == 5u);
    }

    /* 13. blaze-phf: slots, buckets, name_hash, seeded hash */
    {
        uint64_t h_fn = blaze_phf__mb_fn_name_hash(make_bytes((const uint8_t *)"fn", 2u));
        uint64_t h_let = blaze_phf__mb_fn_name_hash(make_bytes((const uint8_t *)"let", 3u));
        uint64_t h_seed = blaze_phf__mb_fn_hash(make_bytes((const uint8_t *)"blaze", 5u), UINT64_C(0));
        CHECK(blaze_phf__mb_fn_slots(10u) == 32u);
        CHECK(blaze_phf__mb_fn_buckets(10u) == 3u);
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
        SniffResult png_res = blaze_sniff__mb_fn_sniff_file(make_str("logo.png"), make_bytes(png_head, sizeof(png_head)));
        SniffResult rs_res = blaze_sniff__mb_fn_sniff_file(make_str("src/main.rs"), make_bytes((const uint8_t *)"fn main() {}\n", 13u));

        CHECK(png_res.is_binary);
        CHECK(png_res.label.len == 3u && memcmp(png_res.label.ptr, "PNG", 3u) == 0);
        CHECK(png_res.dims.tag == 1u);
        CHECK(png_res.dims.data.Some._0._0 == 640u && png_res.dims.data.Some._0._1 == 480u);

        CHECK(!rs_res.is_binary);
        CHECK(rs_res.label.len == 4u && memcmp(rs_res.label.ptr, "Rust", 4u) == 0);
    }

    /* 15. edition: Edition::from_str("2024") */
    {
        Result__Edition__ParseEditionError ed_res = edition__Edition__from_str(make_str("2024"));
        CHECK(ed_res.tag == 0u);
        CHECK(edition__Edition__number(&ed_res.data.Ok._0) == 2024u);
        CHECK(edition__Edition__at_least_2024(ed_res.data.Ok._0));
    }

    /* 16 & 17. blaze-bitflags & blaze-query: macro-only crate TUs linked directly */

    /* 18. blaze-own: xxh64 canonical vector + HostPath rooted/file_name/extension */
    {
        uint64_t h_empty = blaze_own__mb_fn_xxhash__xxh64(make_bytes((const uint8_t *)"", 0u), UINT64_C(0));
        uint64_t h_blaze = blaze_own__mb_fn_xxhash__xxh64(make_bytes((const uint8_t *)"blaze", 5u), UINT64_C(0));
        os_str__HostPath hp = blaze_own__os_str__HostPath__from_text(make_str("/Volumes/Projects/blaze/src/lib.rs"));
        Option__ref_os_str__OsStr fname = blaze_own__os_str__HostPath__file_name(hp);
        Option__ref_os_str__OsStr ext = blaze_own__os_str__HostPath__extension(hp);

        CHECK(h_empty == UINT64_C(0xef46db3751d8e999));
        CHECK(h_blaze != UINT64_C(0) && h_blaze != h_empty);
        CHECK(blaze_own__os_str__HostPath__is_rooted(hp));
        CHECK(fname.tag == 1u && fname.data.Some._0.bytes.len == 6u &&
              memcmp(fname.data.Some._0.bytes.ptr, "lib.rs", 6u) == 0);
        CHECK(ext.tag == 1u && ext.data.Some._0.bytes.len == 2u &&
              memcmp(ext.data.Some._0.bytes.ptr, "rs", 2u) == 0);
    }

    /* 19. blaze-hex: cross-crate hex-encode of blaze-blake3 digest + decode + u32/u64 round-trips */
    {
        uint8_t hex_buf[8];
        uint8_t dec_buf[4];
        uint8_t u32_hex[8];
        uint8_t u64_hex[16];
        Option__u8 nib = blaze_hex__mb_fn_nibble((uint8_t)'f');
        Option__usize elen = blaze_hex__mb_fn_encoded_len(4u);
        Result__str__OutputTooSmall enc_res;
        HexResult__usize__DecodeError dec_res;
        HexResult__u64__DecodeError u64_res;

        CHECK(nib.tag == 1u && nib.data.Some._0 == 15u);
        CHECK(elen.tag == 1u && elen.data.Some._0 == 8u);

        enc_res = blaze_hex__mb_fn_encode_into(make_bytes(b3_abc, 4u), make_bytes_mut(hex_buf, sizeof(hex_buf)));
        CHECK(enc_res.tag == 0u && enc_res.data.Ok._0.len == 8u);
        CHECK(memcmp(enc_res.data.Ok._0.ptr, "6437b3ac", 8u) == 0);

        dec_res = blaze_hex__mb_fn_decode_into(make_bytes((const uint8_t *)"deadbeef", 8u),
                                    make_bytes_mut(dec_buf, sizeof(dec_buf)));
        CHECK(dec_res.tag == 0u && dec_res.data.Ok._0 == 4u);
        CHECK(dec_buf[0] == 0xdeu && dec_buf[1] == 0xadu && dec_buf[2] == 0xbeu && dec_buf[3] == 0xefu);

        blaze_hex__mb_fn_encode_u32(&u32_hex, 0xcafebabeu);
        CHECK(memcmp(u32_hex, "cafebabe", 8u) == 0);

        blaze_hex__mb_fn_encode_u64(&u64_hex, UINT64_C(0x0123456789abcdef));
        CHECK(memcmp(u64_hex, "0123456789abcdef", 16u) == 0);
        u64_res = blaze_hex__mb_fn_decode_u64(make_bytes(u64_hex, sizeof(u64_hex)));
        CHECK(u64_res.tag == 0u && u64_res.data.Ok._0 == UINT64_C(0x0123456789abcdef));
    }

    /* 20. blaze-base64: RFC 4648 STANDARD encode + decode round-trip */
    {
        static const uint8_t STD_SYMS[64] = {
            'A','B','C','D','E','F','G','H','I','J','K','L','M','N','O','P',
            'Q','R','S','T','U','V','W','X','Y','Z','a','b','c','d','e','f',
            'g','h','i','j','k','l','m','n','o','p','q','r','s','t','u','v',
            'w','x','y','z','0','1','2','3','4','5','6','7','8','9','+','/'
        };
        const uint8_t *msg = (const uint8_t *)"Hello, Blaze C99!";
        const size_t msg_len = 17u;
        uint8_t b64_buf[32];
        uint8_t dec_buf[32];
        Alphabet alpha = blaze_base64__Alphabet__new(&STD_SYMS);
        Padding padded;
        Engine eng;
        Result__usize__OutputTooSmall enc_r;
        Base64Result__usize__DecodeError dec_r;

        memset(&padded, 0, sizeof(padded));
        padded.tag = 0u; /* Padding::Padded */
        eng = blaze_base64__Engine__new(&alpha, padded);

        enc_r = blaze_base64__Engine__encode_into(&eng, make_bytes(msg, msg_len), make_bytes_mut(b64_buf, sizeof(b64_buf)));
        CHECK(enc_r.tag == 0u && enc_r.data.Ok._0 == 24u);
        CHECK(memcmp(b64_buf, "SGVsbG8sIEJsYXplIEM5OSE=", 24u) == 0);

        dec_r = blaze_base64__Engine__decode_into(&eng, make_bytes(b64_buf, enc_r.data.Ok._0), make_bytes_mut(dec_buf, sizeof(dec_buf)));
        CHECK(dec_r.tag == 0u && dec_r.data.Ok._0 == msg_len);
        CHECK(memcmp(dec_buf, msg, msg_len) == 0);
    }

    /* 21. blaze-zstd: RFC 8878 single-segment frame header + corrupt magic rejection */
    {
        static const uint8_t zstd_frame[14] = {
            0x28u, 0xb5u, 0x2fu, 0xfdu,
            0x20u, 0x05u,
            0x29u, 0x00u, 0x00u,
            'b', 'l', 'a', 'z', 'e'
        };
        static const uint8_t bad_frame[4] = { 0x00u, 0x01u, 0x02u, 0x03u };
        Result__Option__u64__ZstdError ok_fcs = blaze_zstd__mb_fn_frame_content_size(make_bytes(zstd_frame, sizeof(zstd_frame)));
        Result__Option__u64__ZstdError bad_fcs = blaze_zstd__mb_fn_frame_content_size(make_bytes(bad_frame, sizeof(bad_frame)));

        CHECK(ok_fcs.tag == 0u && ok_fcs.data.Ok._0.tag == 1u && ok_fcs.data.Ok._0.data.Some._0 == UINT64_C(5));
        CHECK(bad_fcs.tag == 1u);
    }

    /* 22. blaze-deflate: RFC 1950 Adler-32 + RFC 1952 ISO-HDLC CRC-32 (one-shot & streaming) */
    {
        uint32_t ad = blaze_deflate__mb_fn_checksum__adler32(make_bytes((const uint8_t *)"Wikipedia", 9u));
        checksum__Adler32 ad_s = blaze_deflate__checksum__Adler32__new();
        uint32_t crc = blaze_deflate__mb_fn_checksum__crc32(make_bytes((const uint8_t *)"123456789", 9u));
        checksum__Crc32 crc_s = blaze_deflate__checksum__Crc32__new();

        CHECK(ad == 0x11e60398u);
        blaze_deflate__checksum__Adler32__update(&ad_s, make_bytes((const uint8_t *)"Wiki", 4u));
        blaze_deflate__checksum__Adler32__update(&ad_s, make_bytes((const uint8_t *)"pedia", 5u));
        CHECK(blaze_deflate__checksum__Adler32__finish(&ad_s) == ad);

        CHECK(crc == 0xcbf43926u);
        blaze_deflate__checksum__Crc32__update(&crc_s, make_bytes((const uint8_t *)"1234", 4u));
        blaze_deflate__checksum__Crc32__update(&crc_s, make_bytes((const uint8_t *)"56789", 5u));
        CHECK(blaze_deflate__checksum__Crc32__finish(&crc_s) == crc);
    }

    /* 23. blaze-glob: PathPattern with ** + POSIX [[:alpha:]] + char ranges */
    {
        Result__path__PathPattern__path__PathPatternError r_rs = blaze_glob__path__PathPattern__new(make_str("src/**/*.rs"));
        Result__path__PathPattern__path__PathPatternError r_cls = blaze_glob__path__PathPattern__new(make_str("mod_[[:alpha:]][0-9].rs"));
        CHECK(r_rs.tag == 0u);
        CHECK(!blaze_glob__path__PathPattern__is_literal(r_rs.data.Ok._0));
        CHECK(blaze_glob__path__PathPattern__matches(r_rs.data.Ok._0, make_str("src/foo/bar.rs")));
        CHECK(blaze_glob__path__PathPattern__matches(r_rs.data.Ok._0, make_str("src/lib.rs")));
        CHECK(!blaze_glob__path__PathPattern__matches(r_rs.data.Ok._0, make_str("src/foo/bar.c")));

        CHECK(r_cls.tag == 0u);
        CHECK(blaze_glob__path__PathPattern__matches(r_cls.data.Ok._0, make_str("mod_a7.rs")));
        CHECK(blaze_glob__path__PathPattern__matches(r_cls.data.Ok._0, make_str("mod_Z0.rs")));
        CHECK(!blaze_glob__path__PathPattern__matches(r_cls.data.Ok._0, make_str("mod_97.rs")));
        CHECK(!blaze_glob__path__PathPattern__matches(r_cls.data.Ok._0, make_str("mod_aa.rs")));
    }

    /* 24. blaze-radix: order-preserving signed key transforms + pack_32 */
    {
        CHECK(blaze_radix__mb_fn_signed_32(-100) < blaze_radix__mb_fn_signed_32(0));
        CHECK(blaze_radix__mb_fn_signed_32(0) < blaze_radix__mb_fn_signed_32(100));
        CHECK(blaze_radix__mb_fn_signed_64(INT64_C(-1)) < blaze_radix__mb_fn_signed_64(INT64_C(0)));
        CHECK(blaze_radix__mb_fn_signed_64(INT64_C(0)) < blaze_radix__mb_fn_signed_64(INT64_C(1)));
        CHECK(blaze_radix__mb_fn_pack_32(0x1234u, 0x5678u) == UINT64_C(0x0000123400005678));
    }

    /* 25. blaze-paths: ConstPath::new / join / as_str / parent / file_name */
    {
        ConstPath base = blaze_paths__ConstPath__new(make_str("tools/mblaze"));
        ConstPath joined = blaze_paths__ConstPath__join(&base, make_str("src"));
        MbStrSlice jstr = blaze_paths__ConstPath__as_str(&joined);
        MbStrSlice jname = blaze_paths__ConstPath__file_name(&joined);
        Option__ConstPath parent = blaze_paths__ConstPath__parent(&joined);

        CHECK(blaze_paths__ConstPath__len(&joined) == 16u);
        CHECK(jstr.len == 16u && memcmp(jstr.ptr, "tools/mblaze/src", 16u) == 0);
        CHECK(jname.len == 3u && memcmp(jname.ptr, "src", 3u) == 0);
        CHECK(parent.tag == 1u);
        {
            MbStrSlice pstr = blaze_paths__ConstPath__as_str(&parent.data.Some._0);
            CHECK(pstr.len == 12u && memcmp(pstr.ptr, "tools/mblaze", 12u) == 0);
        }
    }

    /* 26. blaze-spin: SpinWait 16-round bounded backoff on real POSIX sched_yield */
    {
        SpinWait sw = blaze_spin__SpinWait__new();
        uint32_t rounds = 0u;
        while (blaze_spin__SpinWait__spin(&sw)) {
            rounds += 1u;
        }
        CHECK(rounds == 16u);
    }

    /* 27. blaze-data: Int signed/unsigned + Kind::name + reflect::TypeTag */
    {
        value__Int neg = blaze_data__value__Int__from_i64(INT64_C(-42));
        value__Int pos = blaze_data__value__Int__from_u64(UINT64_C(1337));
        Option__i64 neg_i64 = blaze_data__value__Int__as_i64(neg);
        Option__u64 neg_u64 = blaze_data__value__Int__as_u64(neg);
        Option__u64 pos_u64 = blaze_data__value__Int__as_u64(pos);
        value__Kind k_int;
        MbStrSlice k_name;
        reflect__TypeTag tag_u64 = blaze_data__reflect__TypeTag__from_tag_str(make_str("u64"));
        MbStrSlice tag_str = blaze_data__reflect__TypeTag__as_str(tag_u64);

        CHECK(blaze_data__value__Int__is_negative(neg));
        CHECK(neg_i64.tag == 1u && neg_i64.data.Some._0 == INT64_C(-42));
        CHECK(neg_u64.tag == 0u);
        CHECK(!blaze_data__value__Int__is_negative(pos));
        CHECK(pos_u64.tag == 1u && pos_u64.data.Some._0 == UINT64_C(1337));

        memset(&k_int, 0, sizeof(k_int));
        k_int.tag = 2u; /* value__Kind::Int */
        k_name = blaze_data__value__Kind__name(k_int);
        CHECK(k_name.len == 7u && memcmp(k_name.ptr, "integer", 7u) == 0);

        CHECK(blaze_data__reflect__TypeTag__is_primitive(tag_u64));
        CHECK(tag_str.len == 3u && memcmp(tag_str.ptr, "u64", 3u) == 0);
    }

    /* 28. blaze-semver: Cursor major.minor.patch parse + SemVer 2.0 pre-release Ord */
    {
        SemverLimits lim;
        Result__SemverCursor__SemverError cur_res;
        SemverPart p_major;
        SemverPart p_minor;
        SemverPart p_patch;
        Result__u64__SemverError n_maj;
        Result__u64__SemverError n_min;
        Result__u64__SemverError n_pat;

        lim.most_len = 1024u;
        lim.most_comparators = 32u;
        memset(&p_major, 0, sizeof(p_major)); p_major.tag = 0u;
        memset(&p_minor, 0, sizeof(p_minor)); p_minor.tag = 1u;
        memset(&p_patch, 0, sizeof(p_patch)); p_patch.tag = 2u;

        cur_res = blaze_semver__Cursor__new(make_str("1.24.7-alpha.2"), lim);
        CHECK(cur_res.tag == 0u);
        n_maj = blaze_semver__Cursor__number(&cur_res.data.Ok._0, p_major);
        CHECK(n_maj.tag == 0u && n_maj.data.Ok._0 == UINT64_C(1));
        CHECK(blaze_semver__Cursor__eat(&cur_res.data.Ok._0, (uint8_t)'.'));
        n_min = blaze_semver__Cursor__number(&cur_res.data.Ok._0, p_minor);
        CHECK(n_min.tag == 0u && n_min.data.Ok._0 == UINT64_C(24));
        CHECK(blaze_semver__Cursor__eat(&cur_res.data.Ok._0, (uint8_t)'.'));
        n_pat = blaze_semver__Cursor__number(&cur_res.data.Ok._0, p_patch);
        CHECK(n_pat.tag == 0u && n_pat.data.Ok._0 == UINT64_C(7));

        const SemverLong two = {0u, 1u, {1u, {.Some = {1u}}}};
        CHECK(blaze_semver__mb_fn_ident__cmp_pre_text(make_str("alpha"), make_str("beta"),
              (SemverLongSlice){&two, 0u}) == MB_ORD_LESS);
        CHECK(blaze_semver__mb_fn_ident__cmp_pre_text(make_str("2"), make_str("10"),
              (SemverLongSlice){&two, 1u}) == MB_ORD_LESS);
    }

    /* 29. blaze-queue: live lock-free ArrayQueue<u64> FIFO push/pop */
    {
        uint64_t qsum;
        qsum = mb_fn_c3_array_queue_fifo_test();
        CHECK(qsum == UINT64_C(100));
    }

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
        blaze_sha256__mb_fn_digest(&sha_ent, make_bytes(det_a, sizeof(det_a)));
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
        "PASS [link_real_crates_driver]: 29/29 real Blaze crates + queue_mono + std_shim + sys_bridge + simd "
        "executed live (%lu checks, 0 ASan/UBSan errors, 0 leaked allocs; "
        "b3=0x%02x s256=0x%02x s1=0x%02x sfi=ok/err leb128=624485 lexer_toks=%lu queue_fifo=100)\n",
        (unsigned long)g_checks,
        (unsigned int)b3_abc[0],
        (unsigned int)s256_abc[0],
        (unsigned int)s1_abc[0],
        (unsigned long)tok_count
    );
    return 0;
}
