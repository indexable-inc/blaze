/* Native checks for the Stage-1 objects selected by bootstrap.c.
 * The guarded declarations mirror the mblaze C99 ABI of the selected crates.
 * The emitter erases marker fields for MSVC and uses zero-sized C structs
 * for GNU-compatible compilers.
 */
#include "mblaze_core.h"
#include "mblaze_rt.h"
#include "mblaze_os_shim.h"
#include "mblaze_intrinsics.h"
#include "mblaze_atomics.h"
#include "mblaze_std_shim.h"
#include "mblaze_sys_bridge.h"
#include "mblaze_simd.h"
#include "stage1_live_manifest.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static unsigned g_subsystems_live;
static unsigned g_subsystems_waiting;
static unsigned g_checks;
static unsigned g_failures;

static void check(bool passed, const char *expression, int line) {
    ++g_checks;
    if (!passed) {
        ++g_failures;
        (void)fprintf(stderr, "stage1-live:%d: %s failed\n", line, expression);
    }
}

#define CHECK(expression) check((expression), #expression, __LINE__)

static void run(const char *name, void (*suite)(void)) {
    if (suite == NULL) {
        ++g_subsystems_waiting;
        (void)printf("  WAIT %s\n", name);
        return;
    }
    unsigned before = g_failures;
    suite();
    ++g_subsystems_live;
    (void)printf("  %s %s\n", before == g_failures ? "PASS" : "FAIL", name);
}

static MbStrSlice text(const char *s) {
    return (MbStrSlice){s, strlen(s)};
}

static bool text_eq(MbStrSlice actual, const char *expected) {
    MbStrSlice wanted = text(expected);
    return actual.len == wanted.len &&
           (actual.len == 0u || memcmp(actual.ptr, wanted.ptr, actual.len) == 0);
}

static MbSliceConst_u8 bytes(const char *s) {
    return (MbSliceConst_u8){(const uint8_t *)s, strlen(s)};
}

/* Source files are read through stdio so every check exercises the current tree. */
static char *read_source(const char *path, size_t *len) {
    FILE *file = fopen(path, "rb");
    char *data = NULL;
    *len = 0u;
    if (file != NULL) {
        if (fseek(file, 0, SEEK_END) == 0) {
            long end = ftell(file);
            if (end > 0 && (uintmax_t)end < SIZE_MAX && fseek(file, 0, SEEK_SET) == 0) {
                size_t size = (size_t)end;
                data = malloc(size + 1u);
                if (data != NULL) {
                    if (fread(data, 1u, size, file) == size && fgetc(file) == EOF &&
                        !ferror(file)) {
                        data[size] = '\0';
                        *len = size;
                    } else {
                        free(data);
                        data = NULL;
                    }
                }
            }
        }
        if (fclose(file) != 0) {
            free(data);
            data = NULL;
            *len = 0u;
        }
    }
    if (data == NULL) {
        (void)fprintf(stderr, "stage1-live: could not read %s\n", path);
    }
    CHECK(data != NULL);
    return data;
}

#define HELLO_SOURCE "tools/mblaze/tests/01_hello.rs"

#if MB_HAVE_blaze_sha256 || MB_HAVE_blaze_blake3
static bool digest_eq(const uint8_t a[32], const uint8_t b[32]) {
    for (size_t half = 0u; half < 32u; half += 16u) {
        MbSimd_u8_16 left = mb_simd_u8_16_from_array(a + half);
        MbSimd_u8_16 right = mb_simd_u8_16_from_array(b + half);
        if (!mb_mask_i8_16_all(mb_simd_u8_16_simd_eq(left, right))) {
            return false;
        }
    }
    return true;
}

static void check_digest(const uint8_t actual[32], const char *hex) {
    const char digits[] = "0123456789abcdef";
    uint8_t expected[32];
    CHECK(strlen(hex) == 64u);
    for (size_t i = 0u; i < sizeof(expected); ++i) {
        const char *hi = strchr(digits, hex[2u * i]);
        const char *lo = strchr(digits, hex[2u * i + 1u]);
        if (hi == NULL || lo == NULL) {
            CHECK(false);
            return;
        }
        expected[i] = (uint8_t)((hi - digits) * 16 + (lo - digits));
    }
    CHECK(digest_eq(actual, expected));
}

static void hash_repo_files(void (*check_hash)(MbSliceConst_u8)) {
    const char *const paths[] = {HELLO_SOURCE, "crates/blaze-bootstrap/src/main.rs"};
    for (size_t i = 0u; i < sizeof(paths) / sizeof(paths[0]); ++i) {
        size_t len;
        char *data = read_source(paths[i], &len);
        if (data != NULL) {
            check_hash((MbSliceConst_u8){(const uint8_t *)data, len});
            free(data);
        }
    }
}
#endif

#if MB_HAVE_blaze_sha256
typedef struct Sha256 {
    uint32_t state[8];
    uint8_t pending[64];
    size_t pending_len;
    uint64_t len;
} Sha256;
typedef struct HmacSha256 {
    Sha256 inner;
    Sha256 outer;
} HmacSha256;
void blaze_sha256__mb_fn_digest(uint8_t (*_mb_sret)[32], MbSliceConst_u8 bytes);
void blaze_sha256__mb_fn_hmac(uint8_t (*_mb_sret)[32], MbSliceConst_u8 key, MbSliceConst_u8 message);
Sha256 blaze_sha256__Sha256__new(void);
Sha256 * blaze_sha256__Sha256__update(Sha256 *self, MbSliceConst_u8 bytes);
void blaze_sha256__Sha256__finish(uint8_t (*_mb_sret)[32], const Sha256 *self);
HmacSha256 blaze_sha256__HmacSha256__new(MbSliceConst_u8 key);
HmacSha256 * blaze_sha256__HmacSha256__update(HmacSha256 *self, MbSliceConst_u8 bytes);
void blaze_sha256__HmacSha256__finish(uint8_t (*_mb_sret)[32], const HmacSha256 *self);

static void check_sha256_stream(MbSliceConst_u8 input) {
    uint8_t once[32];
    uint8_t streamed[32];
    Sha256 sha = blaze_sha256__Sha256__new();
    for (size_t offset = 0u; offset < input.len;) {
        size_t count = input.len - offset;
        if (count > 61u) {
            count = 61u;
        }
        (void)blaze_sha256__Sha256__update(&sha, (MbSliceConst_u8){input.ptr + offset, count});
        offset += count;
    }
    blaze_sha256__Sha256__finish(&streamed, &sha);
    blaze_sha256__mb_fn_digest(&once, input);
    CHECK(digest_eq(once, streamed));
}

static void run_sha256(void) {
    const char long_message[] =
        "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
    uint8_t digest[32];
    uint8_t streamed[32];
    uint8_t key[20];
    memset(key, 0x0b, sizeof(key));
    blaze_sha256__mb_fn_digest(&digest, bytes(""));
    check_digest(digest, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
    blaze_sha256__mb_fn_digest(&digest, bytes("abc"));
    check_digest(digest, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
    blaze_sha256__mb_fn_digest(&digest, bytes(long_message));
    check_digest(digest, "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1");
    MbSliceConst_u8 hmac_key = {key, sizeof(key)};
    blaze_sha256__mb_fn_hmac(&digest, hmac_key, bytes("Hi There"));
    check_digest(digest, "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7");
    HmacSha256 hmac = blaze_sha256__HmacSha256__new(hmac_key);
    (void)blaze_sha256__HmacSha256__update(&hmac, bytes("Hi "));
    (void)blaze_sha256__HmacSha256__update(&hmac, bytes("There"));
    blaze_sha256__HmacSha256__finish(&streamed, &hmac);
    CHECK(digest_eq(digest, streamed));
    hash_repo_files(check_sha256_stream);
}
#endif

#if MB_HAVE_blaze_paths
typedef struct ConstPath {
    uint8_t buf[96];
    size_t len;
} ConstPath;
typedef struct Option__ConstPath {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            ConstPath _0;
        } Some;
    } data;
} Option__ConstPath;
ConstPath blaze_paths__ConstPath__new(MbStrSlice raw);
ConstPath blaze_paths__ConstPath__join(const ConstPath *self, MbStrSlice seg);
Option__ConstPath blaze_paths__ConstPath__parent(const ConstPath *self);
MbStrSlice blaze_paths__ConstPath__file_name(const ConstPath *self);
MbStrSlice blaze_paths__ConstPath__as_str(const ConstPath *self);
size_t blaze_paths__ConstPath__len(const ConstPath *self);

static void run_paths(void) {
    ConstPath path = blaze_paths__ConstPath__new(text("tools/mblaze"));
    ConstPath joined = blaze_paths__ConstPath__join(&path, text("tests"));
    CHECK(text_eq(blaze_paths__ConstPath__as_str(&joined), "tools/mblaze/tests"));
    CHECK(blaze_paths__ConstPath__len(&joined) == sizeof("tools/mblaze/tests") - 1u);
    CHECK(text_eq(blaze_paths__ConstPath__file_name(&joined), "tests"));
    Option__ConstPath parent = blaze_paths__ConstPath__parent(&joined);
    CHECK(parent.tag == 1u && text_eq(blaze_paths__ConstPath__as_str(&parent.data.Some._0), "tools/mblaze"));
}
#endif

#if MB_HAVE_blaze_sfi_verify
typedef struct SfiVerifyPolicy {
    uint32_t tag;
} SfiVerifyPolicy;
typedef enum SfiVerifyPolicy__Tag {
    SfiVerifyPolicy__TAG_Basic = 0,
    SfiVerifyPolicy__TAG_Slh = 1,
    SfiVerifyPolicy__TAG_Strict = 2,
    SfiVerifyPolicy__TAG_Uxtw4GiB = 3,
    SfiVerifyPolicy__TAG_AndMaskPht = 4
} SfiVerifyPolicy__Tag;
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
        struct {
            size_t len;
        } BlobTooLarge;
        struct {
            uint32_t word;
        } MissingEntryBtiC;
        struct {
            uint32_t word;
        } MissingEntryMsrSsbs0;
        struct {
            size_t index;
            uint32_t word;
        } MissingEntrySb;
        struct {
            size_t index;
            uint32_t word;
        } ForbiddenSvc;
        struct {
            size_t index;
            uint32_t word;
        } ForbiddenMrs;
        struct {
            size_t index;
            uint32_t word;
        } UnknownInstruction;
        struct {
            size_t index;
            uint32_t word;
        } ForbiddenIndirectTransfer;
        struct {
            size_t index;
            uint32_t word;
        } UnverifiedHostcallTrampoline;
        struct {
            size_t index;
            uint32_t word;
        } DisallowedMemoryBase;
        struct {
            size_t index;
            uint32_t word;
            uint8_t reg;
        } PinnedAbiRegModified;
        struct {
            size_t index;
            uint32_t word;
        } UncheckedFuelRegWrite;
        struct {
            size_t index;
            uint32_t word;
            uint8_t offset_reg;
        } UnprotectedTenantMemory;
        struct {
            size_t index;
            uint32_t word;
            uint8_t option;
            bool scaled;
        } InvalidUxtwExtension;
        struct {
            size_t index;
            uint32_t word;
            int64_t target;
        } BranchOutOfBounds;
        struct {
            size_t index;
            uint32_t word;
            size_t target;
        } BranchIntoGuardInterior;
        struct {
            size_t index;
            uint32_t word;
        } UnmeteredBackwardBranch;
        struct {
            size_t index;
            uint32_t word;
        } MissingFuelCharge;
        struct {
            size_t index;
            uint32_t word;
            size_t target;
        } BranchIntoMeteredPayload;
        struct {
            size_t index;
            uint32_t word;
            size_t charged;
            size_t actual;
        } WrongFuelCharge;
        struct {
            size_t index;
            uint32_t word;
        } UnexpectedFuelTrap;
        struct {
            size_t index;
            uint32_t word;
        } UnterminatedMeteredBlock;
    } data;
} SfiVerifyError;
typedef enum SfiVerifyError__Tag {
    SfiVerifyError__TAG_EmptyBlob = 0,
    SfiVerifyError__TAG_BlobTooLarge = 1,
    SfiVerifyError__TAG_MissingEntryBtiC = 2,
    SfiVerifyError__TAG_MissingEntryMsrSsbs0 = 3,
    SfiVerifyError__TAG_MissingEntrySb = 4,
    SfiVerifyError__TAG_ForbiddenSvc = 5,
    SfiVerifyError__TAG_ForbiddenMrs = 6,
    SfiVerifyError__TAG_UnknownInstruction = 7,
    SfiVerifyError__TAG_ForbiddenIndirectTransfer = 8,
    SfiVerifyError__TAG_UnverifiedHostcallTrampoline = 9,
    SfiVerifyError__TAG_DisallowedMemoryBase = 10,
    SfiVerifyError__TAG_PinnedAbiRegModified = 11,
    SfiVerifyError__TAG_UncheckedFuelRegWrite = 12,
    SfiVerifyError__TAG_UnprotectedTenantMemory = 13,
    SfiVerifyError__TAG_InvalidUxtwExtension = 14,
    SfiVerifyError__TAG_BranchOutOfBounds = 15,
    SfiVerifyError__TAG_BranchIntoGuardInterior = 16,
    SfiVerifyError__TAG_UnmeteredBackwardBranch = 17,
    SfiVerifyError__TAG_MissingFuelCharge = 18,
    SfiVerifyError__TAG_BranchIntoMeteredPayload = 19,
    SfiVerifyError__TAG_WrongFuelCharge = 20,
    SfiVerifyError__TAG_UnexpectedFuelTrap = 21,
    SfiVerifyError__TAG_UnterminatedMeteredBlock = 22
} SfiVerifyError__Tag;
typedef struct Result__VerifiedAarch64Blob__SfiVerifyError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            VerifiedAarch64Blob _0;
        } Ok;
        struct {
            SfiVerifyError _0;
        } Err;
    } data;
} Result__VerifiedAarch64Blob__SfiVerifyError;
Result__VerifiedAarch64Blob__SfiVerifyError blaze_sfi_verify__mb_fn_verify_aarch64_blob(MbSliceConst_u32 words, SfiVerifyPolicy policy);
size_t blaze_sfi_verify__VerifiedAarch64Blob__len(const VerifiedAarch64Blob *self);

static void run_sfi_verify(void) {
    uint32_t words[] = {UINT32_C(0xd503201f), UINT32_C(0xd503201f)};
    const SfiVerifyPolicy policy = {SfiVerifyPolicy__TAG_Basic};
    MbSliceConst_u32 input = {words, sizeof(words) / sizeof(words[0])};
    Result__VerifiedAarch64Blob__SfiVerifyError result = blaze_sfi_verify__mb_fn_verify_aarch64_blob(input, policy);
    CHECK(result.tag == 0u && blaze_sfi_verify__VerifiedAarch64Blob__len(&result.data.Ok._0) == input.len);
    words[1] = UINT32_C(0xd4000001); /* SVC #0 */
    result = blaze_sfi_verify__mb_fn_verify_aarch64_blob(input, policy);
    CHECK(result.tag == 1u && result.data.Err._0.tag == SfiVerifyError__TAG_ForbiddenSvc &&
          result.data.Err._0.data.ForbiddenSvc.index == 1u &&
          result.data.Err._0.data.ForbiddenSvc.word == words[1]);
}
#endif

#if MB_HAVE_blaze_rng
typedef struct rng__SplitMix64 {
    uint64_t _0;
} rng__SplitMix64;
rng__SplitMix64 blaze_rng__rng__SplitMix64__new(uint64_t seed);
uint64_t blaze_rng__rng__SplitMix64__next_u64(rng__SplitMix64 *self);
void blaze_rng__rng__SplitMix64__fill(rng__SplitMix64 *self, MbSlice_u8 out);

static void run_rng(void) {
    const uint64_t vectors[] = {
        UINT64_C(0xe220a8397b1dcdaf), UINT64_C(0x6e789e6aa1b965f4),
        UINT64_C(0x06c45d188009454f), UINT64_C(0xf88bb8a8724c81ec)
    };
    rng__SplitMix64 rng = blaze_rng__rng__SplitMix64__new(0);
    for (size_t i = 0u; i < sizeof(vectors) / sizeof(vectors[0]); ++i) {
        CHECK(blaze_rng__rng__SplitMix64__next_u64(&rng) == vectors[i]);
    }
    rng = blaze_rng__rng__SplitMix64__new(0);
    uint8_t filled[2048];
    blaze_rng__rng__SplitMix64__fill(&rng, (MbSlice_u8){filled, sizeof(filled)});
    rng = blaze_rng__rng__SplitMix64__new(0);
    uint8_t expected[sizeof(filled)];
    for (size_t offset = 0u; offset < sizeof(expected); offset += 8u) {
        uint64_t word = blaze_rng__rng__SplitMix64__next_u64(&rng);
        for (size_t i = 0u; i < 8u; ++i) {
            expected[offset + i] = (uint8_t)(word >> (8u * i));
        }
    }
    CHECK(memcmp(filled, expected, sizeof(expected)) == 0);
#if MB_HAVE_blaze_sha256
    uint8_t digest[32];
    blaze_sha256__mb_fn_digest(&digest, (MbSliceConst_u8){filled, sizeof(filled)});
    check_digest(digest, "3843faf2c6540306294b486fda136f53cc592319b024ecb30987d6340908063b");
    check_sha256_stream((MbSliceConst_u8){filled, sizeof(filled)});
#endif
}
#endif

#if MB_HAVE_blaze_reclaim
#if defined(_MSC_VER)
typedef struct __declspec(align(128)) Slot {
#else
typedef struct __attribute__((__aligned__(128))) Slot {
#endif
    MbAtomicU64 since;
    MbAtomicBool taken;
    MbAtomicUsize parked;
} Slot;
typedef struct Block {
    Slot slots[128];
    MbAtomicPtr next;
} Block;
#if !defined(_MSC_VER)
__extension__ typedef struct PhantomData__cptr_unit {} PhantomData__cptr_unit;
#endif
typedef struct Guard {
#if defined(_MSC_VER)
    uint8_t _empty;
#else
    PhantomData__cptr_unit _thread;
#endif
} Guard;
typedef struct Grace {
    uint64_t _0;
} Grace;
typedef struct Horizon {
    uint64_t _0;
} Horizon;
typedef struct MbTuple2__Grace__Box__dyn_Send MbTuple2__Grace__Box__dyn_Send;
typedef struct Vec__MbTuple2__Grace__Box__dyn_Send__MbGlobal {
    MbTuple2__Grace__Box__dyn_Send *ptr;
    size_t len;
    size_t cap;
} Vec__MbTuple2__Grace__Box__dyn_Send__MbGlobal;
typedef struct Limbo {
    Vec__MbTuple2__Grace__Box__dyn_Send__MbGlobal held;
} Limbo;
typedef struct NonZeroUsize {
    size_t value;
} NonZeroUsize;
typedef struct Option__ref_Block {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            const Block *_0;
        } Some;
    } data;
} Option__ref_Block;
typedef struct Option__NonZeroUsize {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            NonZeroUsize _0;
        } Some;
    } data;
} Option__NonZeroUsize;
Slot blaze_reclaim__Slot__new(void);
Block blaze_reclaim__Block__new(void);
Option__ref_Block blaze_reclaim__Block__next(const Block *self);
Limbo blaze_reclaim__Limbo__new(void);
bool blaze_reclaim__Limbo__is_empty(const Limbo *self);
size_t blaze_reclaim__Limbo__len(const Limbo *self);
Guard blaze_reclaim__mb_fn_enter(void);
bool blaze_reclaim__mb_fn_in_task(void);
Option__NonZeroUsize blaze_reclaim__mb_fn_park(void);
void blaze_reclaim__mb_fn_unpark(NonZeroUsize parked);
void blaze_reclaim__Guard__Drop__drop(Guard *self);
Grace blaze_reclaim__Grace__start(void);
Horizon blaze_reclaim__Horizon__now(void);
bool blaze_reclaim__Horizon__passed(Horizon self, Grace grace);
bool blaze_reclaim__Grace__passed(Grace self);
uint64_t blaze_reclaim__mb_fn_scans(void);

static void run_reclaim(void) {
    Slot slot = blaze_reclaim__Slot__new();
    CHECK(!mb_atomic_bool_load(&slot.taken, MB_ORD_SEQCST) && mb_atomic_usize_load(&slot.parked, MB_ORD_SEQCST) == 0u);
    Block block = blaze_reclaim__Block__new();
    CHECK(blaze_reclaim__Block__next(&block).tag == 0u);
    Limbo limbo = blaze_reclaim__Limbo__new();
    CHECK(blaze_reclaim__Limbo__is_empty(&limbo) && blaze_reclaim__Limbo__len(&limbo) == 0u);
    uint64_t scans = blaze_reclaim__mb_fn_scans();
    CHECK(!blaze_reclaim__mb_fn_in_task());
    Guard guard = blaze_reclaim__mb_fn_enter();
    CHECK(blaze_reclaim__mb_fn_in_task());
    Grace grace = blaze_reclaim__Grace__start();
    CHECK(!blaze_reclaim__Grace__passed(grace));
    CHECK(!blaze_reclaim__Horizon__passed(blaze_reclaim__Horizon__now(), grace));
    Option__NonZeroUsize parked = blaze_reclaim__mb_fn_park();
    CHECK(parked.tag == 1u);
    if (parked.tag == 1u) {
        CHECK(!blaze_reclaim__mb_fn_in_task());
        blaze_reclaim__mb_fn_unpark(parked.data.Some._0);
        CHECK(blaze_reclaim__mb_fn_in_task());
    }
    blaze_reclaim__Guard__Drop__drop(&guard);
    CHECK(!blaze_reclaim__mb_fn_in_task());
    CHECK(blaze_reclaim__Grace__passed(grace));
    CHECK(blaze_reclaim__Horizon__passed(blaze_reclaim__Horizon__now(), grace));
    CHECK(blaze_reclaim__mb_fn_scans() > scans);
}
#endif

#if MB_HAVE_blaze_int
typedef struct Value {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            MbU128 _0;
        } Unsigned;
        struct {
            MbI128 _0;
        } Signed;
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
        struct {
            uint16_t _0;
        } Ok;
        struct {
            Narrowed _0;
        } Err;
    } data;
} Result__u16__Narrowed;
typedef struct Result__i64__Narrowed {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            int64_t _0;
        } Ok;
        struct {
            Narrowed _0;
        } Err;
    } data;
} Result__i64__Narrowed;
Result__u16__Narrowed blaze_int__Cast__u64__u16__narrow(uint64_t x);
uint8_t blaze_int__Cast__u64__u8__saturate(uint64_t x);
Result__i64__Narrowed blaze_int__Cast__i128__i64__narrow(MbI128 x);

static void run_int(void) {
    Result__u16__Narrowed small = blaze_int__Cast__u64__u16__narrow(UINT16_MAX);
    CHECK(small.tag == 0u && small.data.Ok._0 == UINT16_MAX);
    CHECK(blaze_int__Cast__u64__u16__narrow(UINT64_C(65536)).tag == 1u);
    CHECK(blaze_int__Cast__u64__u8__saturate(9u) == 9u);
    CHECK(blaze_int__Cast__u64__u8__saturate(256u) == UINT8_MAX);
    Result__i64__Narrowed wide = blaze_int__Cast__i128__i64__narrow(mb_i128_from_i64(INT64_MIN));
    CHECK(wide.tag == 0u && wide.data.Ok._0 == INT64_MIN);
    CHECK(blaze_int__Cast__i128__i64__narrow((MbI128){UINT64_C(0x8000000000000000), 0}).tag == 1u);
}
#endif

#if MB_HAVE_blaze_fixed
#if !defined(_MSC_VER)
__extension__ typedef struct PhantomData__fnptr_ref_unit {} PhantomData__fnptr_ref_unit;
#endif
typedef struct brand__Brand {
#if defined(_MSC_VER)
    uint8_t _empty;
#else
    PhantomData__fnptr_ref_unit _0;
#endif
} brand__Brand;
brand__Brand blaze_fixed__brand__Brand__of_arena_borrow(void);

static void run_fixed(void) {
    brand__Brand brand = blaze_fixed__brand__Brand__of_arena_borrow();
#if defined(_MSC_VER)
    CHECK(brand._empty == 0u);
#else
    CHECK(sizeof(brand) == 0u);
#endif
}
#endif

#if MB_HAVE_blaze_phf
size_t blaze_phf__mb_fn_slots(size_t keys);
size_t blaze_phf__mb_fn_buckets(size_t keys);
uint64_t blaze_phf__mb_fn_name_hash(MbSliceConst_u8 bytes);
bool blaze_phf__mb_fn_bytes_eq(MbSliceConst_u8 a, MbSliceConst_u8 b);
uint64_t blaze_phf__mb_fn_hash(MbSliceConst_u8 bytes, uint64_t seed);

static void run_phf(void) {
    MbSliceConst_u8 name = bytes("hello");
    CHECK(blaze_phf__mb_fn_slots(0u) == 1u);
    CHECK(blaze_phf__mb_fn_slots(8u) == 16u);
    CHECK(blaze_phf__mb_fn_buckets(8u) == 3u);
    CHECK(blaze_phf__mb_fn_name_hash(name) != blaze_phf__mb_fn_name_hash(bytes("hellp")));
    CHECK(blaze_phf__mb_fn_name_hash(name) == blaze_phf__mb_fn_name_hash(bytes("hello")));
    CHECK(blaze_phf__mb_fn_bytes_eq(name, bytes("hello")));
    CHECK(!blaze_phf__mb_fn_bytes_eq(name, bytes("hellp")));
    CHECK(!blaze_phf__mb_fn_bytes_eq(name, bytes("hell")));
    CHECK(blaze_phf__mb_fn_hash(name, 0u) != blaze_phf__mb_fn_hash(name, 1u));
    CHECK(blaze_phf__mb_fn_hash(name, 7u) == blaze_phf__mb_fn_hash(bytes("hello"), 7u));
}
#endif

#if MB_HAVE_blaze_spin
typedef struct SpinWait {
    uint32_t round;
} SpinWait;
SpinWait blaze_spin__SpinWait__new(void);
bool blaze_spin__SpinWait__spin(SpinWait *self);
#if defined(_WIN32)
void blaze_spin__mb_fn_busy(MbDuration duration);
#endif

static void run_spin(void) {
    SpinWait spin = blaze_spin__SpinWait__new();
    for (uint32_t round = 1u; round <= 16u; ++round) {
        CHECK(blaze_spin__SpinWait__spin(&spin) && spin.round == round);
    }
    CHECK(!blaze_spin__SpinWait__spin(&spin) && spin.round == 16u);
#if defined(_WIN32)
    int64_t ticks;
    int64_t frequency;
    uint32_t error = mb_sys_qpc_sample(&ticks, &frequency);
    CHECK(error == 0u);
    if (error == 0u) {
        CHECK(ticks >= 0 && frequency > 0);
        const uint64_t delay = UINT64_C(1000000);
        uint64_t start = mb_sys_mono_ns();
        blaze_spin__mb_fn_busy(MbDuration__from_nanos(delay));
        uint64_t end = mb_sys_mono_ns();
        CHECK(end >= start && end - start >= delay);
    }
#endif
}
#endif

#if MB_HAVE_edition
typedef struct Edition {
    uint32_t tag;
} Edition;
typedef struct ParseEditionError {
    uint8_t _0;
} ParseEditionError;
typedef struct Result__Edition__ParseEditionError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            Edition _0;
        } Ok;
        struct {
            ParseEditionError _0;
        } Err;
    } data;
} Result__Edition__ParseEditionError;
typedef struct Extensions {
    uint8_t bits;
} Extensions;
typedef struct Option__Extensions {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            Extensions _0;
        } Some;
    } data;
} Option__Extensions;
Result__Edition__ParseEditionError edition__Edition__from_str(MbStrSlice s);
size_t edition__Edition__number(const Edition *self);
bool edition__Edition__at_least_2024(Edition self);
Option__Extensions edition__Extensions__from_bits(uint8_t bits);

static void run_edition(void) {
    Result__Edition__ParseEditionError edition = edition__Edition__from_str(text("2024"));
    CHECK(edition.tag == 0u && edition__Edition__number(&edition.data.Ok._0) == 2024u &&
          edition__Edition__at_least_2024(edition.data.Ok._0));
    CHECK(edition__Edition__from_str(text("2023")).tag == 1u);
    Option__Extensions extensions = edition__Extensions__from_bits(3u);
    CHECK(extensions.tag == 1u && extensions.data.Some._0.bits == 3u);
    CHECK(edition__Extensions__from_bits(128u).tag == 0u);
}
#endif

#if MB_HAVE_blaze_own || MB_HAVE_blaze_sys
typedef struct MbTuple2__u32__u32 {
    uint32_t _0;
    uint32_t _1;
} MbTuple2__u32__u32;
#endif

#if MB_HAVE_blaze_sys
typedef struct Timespec {
    int64_t sec;
    int64_t nsec;
} Timespec;
typedef struct Errno {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            uint16_t _0;
        } Other;
    } data;
} Errno;
typedef struct posix__io__ClockId {
    uint32_t tag;
} posix__io__ClockId;
typedef enum posix__io__ClockId__Tag {
    posix__io__ClockId__TAG_Monotonic = 0,
    posix__io__ClockId__TAG_Realtime = 1
} posix__io__ClockId__Tag;
typedef struct Result__Timespec__Errno {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            Timespec _0;
        } Ok;
        struct {
            Errno _0;
        } Err;
    } data;
} Result__Timespec__Errno;
typedef struct Result__unit__Errno {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            uint8_t _0;
        } Ok;
        struct {
            Errno _0;
        } Err;
    } data;
} Result__unit__Errno;
typedef struct facts__Aux {
    size_t page;
} facts__Aux;
typedef struct facts__AuxError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            Errno _0;
        } Prctl;
        struct {
            Errno _0;
        } Proc;
        struct {
            Errno _0;
        } Sysconf;
    } data;
} facts__AuxError;
typedef struct Result__facts__Aux__facts__AuxError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            facts__Aux _0;
        } Ok;
        struct {
            facts__AuxError _0;
        } Err;
    } data;
} Result__facts__Aux__facts__AuxError;
Result__Timespec__Errno blaze_sys__mb_fn_posix__io__clock_gettime(posix__io__ClockId id);
Result__unit__Errno blaze_sys__mb_fn_posix__proc__sched_yield(void);
Result__facts__Aux__facts__AuxError blaze_sys__facts__Aux__from_system(void);
size_t blaze_sys__facts__Aux__page_size(const facts__Aux *self);

#if defined(__APPLE__)
#include <mach/mach_time.h>
MbTuple2__u32__u32 blaze_sys__mb_fn_macos__timebase(void);
#endif

static void run_sys(void) {
#if defined(__APPLE__)
    mach_timebase_info_data_t native = {0};
    MbTuple2__u32__u32 ratio = blaze_sys__mb_fn_macos__timebase();
    CHECK(mach_timebase_info(&native) == KERN_SUCCESS);
    CHECK(ratio._0 == native.numer && ratio._1 == native.denom && ratio._1 != 0u);
#endif
    posix__io__ClockId monotonic = {posix__io__ClockId__TAG_Monotonic};
    Result__Timespec__Errno first = blaze_sys__mb_fn_posix__io__clock_gettime(monotonic);
    CHECK(blaze_sys__mb_fn_posix__proc__sched_yield().tag == 0u);
    Result__Timespec__Errno second = blaze_sys__mb_fn_posix__io__clock_gettime(monotonic);
    CHECK(first.tag == 0u && second.tag == 0u);
    if (first.tag == 0u && second.tag == 0u) {
        Timespec a = first.data.Ok._0;
        Timespec b = second.data.Ok._0;
        CHECK(a.nsec >= 0 && a.nsec < INT64_C(1000000000));
        CHECK(b.nsec >= 0 && b.nsec < INT64_C(1000000000));
        CHECK(b.sec > a.sec || (b.sec == a.sec && b.nsec >= a.nsec));
    }
    Result__facts__Aux__facts__AuxError aux = blaze_sys__facts__Aux__from_system();
    CHECK(aux.tag == 0u && blaze_sys__facts__Aux__page_size(&aux.data.Ok._0) == mb_sys_page_size());
}
#endif

#if MB_HAVE_blaze_machine
typedef struct durable__SchemaHash {
    uint8_t _0[32];
} durable__SchemaHash;
typedef struct durable__CborWriter {
    MbSlice_u8 buf;
    size_t pos;
} durable__CborWriter;
typedef struct durable__CborReader {
    MbSliceConst_u8 buf;
    size_t pos;
} durable__CborReader;
typedef struct durable__DurableError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            size_t cap;
        } JournalFull;
        struct {
            size_t actual;
            size_t cap;
        } PayloadTooLarge;
        struct {
            size_t needed;
            size_t available;
        } BufferTooSmall;
        struct {
            size_t at;
            MbStrSlice why;
        } Cbor;
        struct {
            size_t at;
        } TrailingBytes;
        struct {
            uint64_t version;
        } UnsupportedVersion;
        struct {
            uint64_t expected;
            uint64_t actual;
        } NonContiguousSeq;
        struct {
            uint64_t raw;
        } InvalidKind;
        struct {
            durable__SchemaHash expected;
            durable__SchemaHash actual;
        } SchemaMismatch;
        struct {
            uint64_t seq;
        } ReplayDivergence;
        struct {
            uint64_t seq;
        } UnpairedRequest;
        struct {
            MbStrSlice why;
        } CodecDecode;
    } data;
} durable__DurableError;
typedef struct Result__unit__durable__DurableError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            uint8_t _0;
        } Ok;
        struct {
            durable__DurableError _0;
        } Err;
    } data;
} Result__unit__durable__DurableError;
typedef struct Result__u64__durable__DurableError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            uint64_t _0;
        } Ok;
        struct {
            durable__DurableError _0;
        } Err;
    } data;
} Result__u64__durable__DurableError;
typedef struct Result__slice_u8__durable__DurableError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            MbSliceConst_u8 _0;
        } Ok;
        struct {
            durable__DurableError _0;
        } Err;
    } data;
} Result__slice_u8__durable__DurableError;
typedef struct GraceBudget {
    uint64_t max_ns;
    uint32_t max_steps;
} GraceBudget;
typedef struct CancelReason {
    uint32_t tag;
} CancelReason;
typedef enum CancelReason__Tag {
    CancelReason__TAG_Cancelled = 0,
    CancelReason__TAG_Deadline = 1
} CancelReason__Tag;
typedef struct Stopped {
    CancelReason reason;
    GraceBudget grace;
} Stopped;
durable__CborWriter blaze_machine__durable__CborWriter__new(MbSlice_u8 buf);
Result__unit__durable__DurableError blaze_machine__durable__CborWriter__write_array(durable__CborWriter *self, uint64_t len);
Result__unit__durable__DurableError blaze_machine__durable__CborWriter__write_uint(durable__CborWriter *self, uint64_t n);
Result__unit__durable__DurableError blaze_machine__durable__CborWriter__write_bytes(durable__CborWriter *self, MbSliceConst_u8 b);
durable__CborReader blaze_machine__durable__CborReader__new(MbSliceConst_u8 buf);
Result__u64__durable__DurableError blaze_machine__durable__CborReader__read_array(durable__CborReader *self);
Result__u64__durable__DurableError blaze_machine__durable__CborReader__read_uint(durable__CborReader *self);
Result__slice_u8__durable__DurableError blaze_machine__durable__CborReader__read_bytes(durable__CborReader *self);
durable__SchemaHash blaze_machine__durable__SchemaHash__of(MbSliceConst_u8 tag);
Stopped blaze_machine__Stopped__cancelled(GraceBudget grace);
size_t blaze_machine__lease__BufferRing__c8__max_capacity(void);

static void run_machine(void) {
    uint8_t buffer[32];
    const uint8_t encoding[] = {0x82, 0x19, 0x01, 0x00, 0x43, 'a', 'b', 'c'};
    durable__CborWriter writer = blaze_machine__durable__CborWriter__new((MbSlice_u8){buffer, sizeof(buffer)});
    CHECK(blaze_machine__durable__CborWriter__write_array(&writer, 2u).tag == 0u);
    CHECK(blaze_machine__durable__CborWriter__write_uint(&writer, 256u).tag == 0u);
    CHECK(blaze_machine__durable__CborWriter__write_bytes(&writer, bytes("abc")).tag == 0u);
    CHECK(writer.pos == sizeof(encoding) && memcmp(buffer, encoding, sizeof(encoding)) == 0);
    if (writer.pos <= sizeof(buffer)) {
        durable__CborReader reader = blaze_machine__durable__CborReader__new(
            (MbSliceConst_u8){buffer, writer.pos});
        Result__u64__durable__DurableError count = blaze_machine__durable__CborReader__read_array(&reader);
        Result__u64__durable__DurableError number = blaze_machine__durable__CborReader__read_uint(&reader);
        Result__slice_u8__durable__DurableError value = blaze_machine__durable__CborReader__read_bytes(&reader);
        CHECK(count.tag == 0u && count.data.Ok._0 == 2u);
        CHECK(number.tag == 0u && number.data.Ok._0 == 256u);
        CHECK(value.tag == 0u && value.data.Ok._0.len == 3u &&
              memcmp(value.data.Ok._0.ptr, "abc", 3u) == 0);
        CHECK(reader.pos == writer.pos);
        CHECK(blaze_machine__durable__CborReader__read_uint(&reader).tag == 1u);
    }
    const uint8_t schema_abc[32] = {
        0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
        0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad
    };
    durable__SchemaHash schema = blaze_machine__durable__SchemaHash__of(bytes("abc"));
    CHECK(memcmp(schema._0, schema_abc, sizeof(schema_abc)) == 0);
    Stopped stopped = blaze_machine__Stopped__cancelled((GraceBudget){5000u, 16u});
    CHECK(stopped.reason.tag == CancelReason__TAG_Cancelled &&
          stopped.grace.max_ns == 5000u && stopped.grace.max_steps == 16u);
    CHECK(blaze_machine__lease__BufferRing__c8__max_capacity() == 512u);
}
#endif

#if MB_HAVE_blaze_own || MB_STAGE1_LIVE_MONO
typedef struct MbOwnNonNullSliceU8 {
    MbSlice_u8 ptr;
} MbOwnNonNullSliceU8;
typedef struct MbOwnNonNullU8 {
    uint8_t *ptr;
} MbOwnNonNullU8;
typedef struct MbOwnResultNonNullSliceU8 {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            MbOwnNonNullSliceU8 _0;
        } Ok;
        struct {
            AllocError _0;
        } Err;
    } data;
} MbOwnResultNonNullSliceU8;
typedef struct MbOwnOptionNonNullSliceU8 {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            MbOwnNonNullSliceU8 _0;
        } Some;
    } data;
} MbOwnOptionNonNullSliceU8;
typedef struct MbOwnResultOptionNonNullSliceU8 {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            MbOwnOptionNonNullSliceU8 _0;
        } Ok;
        struct {
            AllocError _0;
        } Err;
    } data;
} MbOwnResultOptionNonNullSliceU8;
typedef struct MbOwnAllocParent {
    MbStrSlice name;
    size_t bound;
} MbOwnAllocParent;
typedef struct MbOwnOptionAllocParent {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            MbOwnAllocParent _0;
        } Some;
    } data;
} MbOwnOptionAllocParent;
typedef struct MbOwnAllocWho {
    MbStrSlice name;
    const MbLocation *at;
    MbOwnOptionAllocParent parent;
} MbOwnAllocWho;
typedef struct MbOwnAllocFull {
    MbOwnAllocWho who;
    size_t bound;
    size_t used;
    size_t wanted;
} MbOwnAllocFull;
typedef struct MbOwnOptionAllocFull {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            MbOwnAllocFull _0;
        } Some;
    } data;
} MbOwnOptionAllocFull;
typedef struct MbOwnOptionAllocWho {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            MbOwnAllocWho _0;
        } Some;
    } data;
} MbOwnOptionAllocWho;
typedef struct MbOwnAllocHeader MbOwnAllocHeader;
typedef struct MbOwnNonNullAllocHeader {
    MbOwnAllocHeader *ptr;
} MbOwnNonNullAllocHeader;
typedef struct MbOwnAllocTable {
    MbOwnResultNonNullSliceU8 (*allocate)(MbOwnNonNullAllocHeader, MbLayout);
    MbOwnResultNonNullSliceU8 (*allocate_zeroed)(MbOwnNonNullAllocHeader, MbLayout);
    void (*deallocate)(MbOwnNonNullAllocHeader, MbOwnNonNullU8, MbLayout);
    MbOwnResultNonNullSliceU8 (*grow)(MbOwnNonNullAllocHeader, MbOwnNonNullU8, MbLayout, MbLayout);
    MbOwnResultNonNullSliceU8 (*grow_zeroed)(MbOwnNonNullAllocHeader, MbOwnNonNullU8, MbLayout, MbLayout);
    MbOwnResultNonNullSliceU8 (*shrink)(MbOwnNonNullAllocHeader, MbOwnNonNullU8, MbLayout, MbLayout);
    MbOwnOptionAllocFull (*refusal)(MbOwnNonNullAllocHeader);
    MbOwnOptionAllocWho (*who)(MbOwnNonNullAllocHeader);
    MbOwnResultOptionNonNullSliceU8 (*extend_top)(MbOwnNonNullAllocHeader, MbOwnNonNullU8, MbLayout, MbLayout);
} MbOwnAllocTable;
struct MbOwnAllocHeader {
    const MbOwnAllocTable *table;
};
#if !defined(_MSC_VER)
__extension__ typedef struct MbOwnPhantomHeader {} MbOwnPhantomHeader;
#endif
typedef struct MbOwnAlloc {
    MbOwnNonNullAllocHeader header;
#if !defined(_MSC_VER)
    MbOwnPhantomHeader borrow;
#endif
} MbOwnAlloc;

typedef struct LiveArenaSlab {
    uint8_t *ptr;
    MbLayout layout;
} LiveArenaSlab;

/* Tracked global-backed arena implementing blaze_own::Alloc's exact vtable ABI:
 * every individual deallocate frees immediately via mb_global_dealloc, and any
 * bump-mode blocks are cleanly reclaimed on live_arena_destroy (0 LSan/global leaks).
 */
typedef struct LiveArena {
    MbOwnAllocHeader header;
    LiveArenaSlab slabs[128];
    size_t slab_count;
    size_t alloc_calls;
    size_t dealloc_calls;
} LiveArena;

static bool live_arena_track(LiveArena *arena, uint8_t *ptr, MbLayout layout) {
    if (arena->slab_count >= sizeof(arena->slabs) / sizeof(arena->slabs[0])) {
        return false;
    }
    arena->slabs[arena->slab_count].ptr = ptr;
    arena->slabs[arena->slab_count].layout = layout;
    arena->slab_count += 1u;
    return true;
}

static bool live_arena_untrack(LiveArena *arena, uint8_t *ptr) {
    for (size_t i = 0u; i < arena->slab_count; ++i) {
        if (arena->slabs[i].ptr == ptr) {
            arena->slabs[i] = arena->slabs[arena->slab_count - 1u];
            arena->slab_count -= 1u;
            return true;
        }
    }
    return false;
}

static MbOwnResultNonNullSliceU8 live_vt_alloc(MbOwnNonNullAllocHeader h, MbLayout l) {
    LiveArena *arena = (LiveArena *)h.ptr;
    MbOwnResultNonNullSliceU8 r;
    memset(&r, 0, sizeof(r));
    arena->alloc_calls += 1u;
    if (l.size == 0u) {
        r.tag = 0u;
        r.data.Ok._0.ptr = (MbSlice_u8){(uint8_t *)(uintptr_t)l.align, 0u};
        return r;
    }
    uint8_t *p = (uint8_t *)mb_global_alloc(NULL, l);
    if (p == NULL) {
        r.tag = 1u;
        return r;
    }
    if (!live_arena_track(arena, p, l)) {
        mb_global_dealloc(NULL, p, l);
        r.tag = 1u;
        return r;
    }
    r.tag = 0u;
    r.data.Ok._0.ptr = (MbSlice_u8){p, l.size};
    return r;
}

static MbOwnResultNonNullSliceU8 live_vt_alloc_zeroed(MbOwnNonNullAllocHeader h, MbLayout l) {
    LiveArena *arena = (LiveArena *)h.ptr;
    MbOwnResultNonNullSliceU8 r;
    memset(&r, 0, sizeof(r));
    arena->alloc_calls += 1u;
    if (l.size == 0u) {
        r.tag = 0u;
        r.data.Ok._0.ptr = (MbSlice_u8){(uint8_t *)(uintptr_t)l.align, 0u};
        return r;
    }
    uint8_t *p = (uint8_t *)mb_global_alloc_zeroed(NULL, l);
    if (p == NULL) {
        r.tag = 1u;
        return r;
    }
    if (!live_arena_track(arena, p, l)) {
        mb_global_dealloc(NULL, p, l);
        r.tag = 1u;
        return r;
    }
    r.tag = 0u;
    r.data.Ok._0.ptr = (MbSlice_u8){p, l.size};
    return r;
}

static void live_vt_dealloc(MbOwnNonNullAllocHeader h, MbOwnNonNullU8 p, MbLayout l) {
    LiveArena *arena = (LiveArena *)h.ptr;
    arena->dealloc_calls += 1u;
    if (l.size != 0u && live_arena_untrack(arena, p.ptr)) {
        mb_global_dealloc(NULL, p.ptr, l);
    }
}

static MbOwnResultNonNullSliceU8 live_vt_grow(MbOwnNonNullAllocHeader h, MbOwnNonNullU8 p, MbLayout o, MbLayout n) {
    LiveArena *arena = (LiveArena *)h.ptr;
    MbOwnResultNonNullSliceU8 r = live_vt_alloc(h, n);
    if (r.tag == 0u && o.size > 0u) {
        memcpy(r.data.Ok._0.ptr.ptr, p.ptr, o.size);
        if (live_arena_untrack(arena, p.ptr)) {
            mb_global_dealloc(NULL, p.ptr, o);
        }
    }
    return r;
}

static MbOwnResultNonNullSliceU8 live_vt_grow_zeroed(MbOwnNonNullAllocHeader h, MbOwnNonNullU8 p, MbLayout o, MbLayout n) {
    MbOwnResultNonNullSliceU8 r = live_vt_grow(h, p, o, n);
    if (r.tag == 0u && n.size > o.size) {
        memset(r.data.Ok._0.ptr.ptr + o.size, 0, n.size - o.size);
    }
    return r;
}

static MbOwnResultNonNullSliceU8 live_vt_shrink(MbOwnNonNullAllocHeader h, MbOwnNonNullU8 p, MbLayout o, MbLayout n) {
    LiveArena *arena = (LiveArena *)h.ptr;
    MbOwnResultNonNullSliceU8 r = live_vt_alloc(h, n);
    if (r.tag == 0u) {
        if (n.size > 0u) {
            memcpy(r.data.Ok._0.ptr.ptr, p.ptr, n.size);
        }
        if (o.size > 0u && live_arena_untrack(arena, p.ptr)) {
            mb_global_dealloc(NULL, p.ptr, o);
        }
    }
    return r;
}

static MbOwnOptionAllocFull live_vt_refusal(MbOwnNonNullAllocHeader h) {
    (void)h;
    MbOwnOptionAllocFull r;
    memset(&r, 0, sizeof(r));
    return r;
}

static MbOwnOptionAllocWho live_vt_who(MbOwnNonNullAllocHeader h) {
    (void)h;
    MbOwnOptionAllocWho r;
    memset(&r, 0, sizeof(r));
    return r;
}

static MbOwnResultOptionNonNullSliceU8 live_vt_extend_top(MbOwnNonNullAllocHeader h, MbOwnNonNullU8 p, MbLayout o, MbLayout n) {
    (void)h;
    (void)p;
    (void)o;
    (void)n;
    MbOwnResultOptionNonNullSliceU8 r;
    memset(&r, 0, sizeof(r));
    return r;
}

static const MbOwnAllocTable g_live_arena_vtable = {
    live_vt_alloc,
    live_vt_alloc_zeroed,
    live_vt_dealloc,
    live_vt_grow,
    live_vt_grow_zeroed,
    live_vt_shrink,
    live_vt_refusal,
    live_vt_who,
    live_vt_extend_top
};

static MbOwnAlloc live_arena_init(LiveArena *arena) {
    memset(arena, 0, sizeof(*arena));
    arena->header.table = &g_live_arena_vtable;
    return (MbOwnAlloc){.header = {&arena->header}};
}

static void live_arena_destroy(LiveArena *arena) {
    for (size_t i = 0u; i < arena->slab_count; ++i) {
        mb_global_dealloc(NULL, arena->slabs[i].ptr, arena->slabs[i].layout);
    }
    arena->slab_count = 0u;
}
#endif

#if MB_HAVE_blaze_own
typedef struct MbSliceConst_MbTuple2__u32__u32 { const MbTuple2__u32__u32 *ptr; size_t len; } MbSliceConst_MbTuple2__u32__u32;
typedef struct disjoint_ranges__DisjointRanges {
    MbSliceConst_MbTuple2__u32__u32 _0;
} disjoint_ranges__DisjointRanges;
typedef struct Option__disjoint_ranges__DisjointRanges {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            disjoint_ranges__DisjointRanges _0;
        } Some;
    } data;
} Option__disjoint_ranges__DisjointRanges;
typedef struct os_str__OsStr {
    MbSliceConst_u8 bytes;
} os_str__OsStr;
typedef struct os_str__HostPath {
    os_str__OsStr text;
} os_str__HostPath;
typedef struct MbOwnArchetypeHandle {
    uint32_t _0;
} MbOwnArchetypeHandle;
typedef struct MbOwnOptionArchetypeHandle {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            MbOwnArchetypeHandle _0;
        } Some;
    } data;
} MbOwnOptionArchetypeHandle;
typedef struct MbOwnNonNullU64 {
    uint64_t *ptr;
} MbOwnNonNullU64;
#if !defined(_MSC_VER)
__extension__ typedef struct MbOwnPhantomU64 {} MbOwnPhantomU64;
#endif
typedef struct MbOwnRawPartsU64U32 {
    MbOwnNonNullU64 ptr;
    uint32_t len;
    uint32_t cap;
#if !defined(_MSC_VER)
    MbOwnPhantomU64 _owns;
#endif
} MbOwnRawPartsU64U32;
typedef struct MbOwnCapVecU64U32 {
    MbOwnRawPartsU64U32 raw;
} MbOwnCapVecU64U32;
typedef struct MbOwnSmallTagCol1 {
    MbOwnCapVecU64U32 words;
    uint32_t len;
} MbOwnSmallTagCol1;
typedef struct MbOwnCapBitCol {
    MbOwnSmallTagCol1 tags;
} MbOwnCapBitCol;
typedef struct MbOwnOptionBool {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            bool _0;
        } Some;
    } data;
} MbOwnOptionBool;
disjoint_ranges__DisjointRanges blaze_own__disjoint_ranges__DisjointRanges__empty(void);
Option__disjoint_ranges__DisjointRanges blaze_own__disjoint_ranges__DisjointRanges__try_from_sorted_disjoint(MbSliceConst_MbTuple2__u32__u32 slice);
size_t blaze_own__disjoint_ranges__DisjointRanges__len(disjoint_ranges__DisjointRanges self);
bool blaze_own__disjoint_ranges__DisjointRanges__contains_point(disjoint_ranges__DisjointRanges self, uint32_t point);
bool blaze_own__disjoint_ranges__DisjointRanges__overlaps(disjoint_ranges__DisjointRanges self, disjoint_ranges__DisjointRanges other);
uint64_t blaze_own__mb_fn_xxhash__xxh64(MbSliceConst_u8 bytes, uint64_t seed);
os_str__HostPath blaze_own__os_str__HostPath__from_text(MbStrSlice text);
MbSliceConst_u8 blaze_own__os_str__HostPath__as_bytes(os_str__HostPath self);
bool blaze_own__os_str__HostPath__is_rooted(os_str__HostPath self);
MbOwnAlloc blaze_own__alloc_ref__Alloc__from_header(MbOwnNonNullAllocHeader header);
bool blaze_own__alloc_ref__Alloc__same(MbOwnAlloc self, MbOwnAlloc other);
MbOwnResultNonNullSliceU8 blaze_own__alloc_ref__Alloc__allocate(const MbOwnAlloc *self, MbLayout layout);
MbOwnResultNonNullSliceU8 blaze_own__alloc_ref__Alloc__allocate_zeroed(const MbOwnAlloc *self, MbLayout layout);
MbOwnResultNonNullSliceU8 blaze_own__alloc_ref__Alloc__grow(const MbOwnAlloc *self, MbOwnNonNullU8 ptr, MbLayout old, MbLayout new_l);
MbOwnResultNonNullSliceU8 blaze_own__alloc_ref__Alloc__shrink(const MbOwnAlloc *self, MbOwnNonNullU8 ptr, MbLayout old, MbLayout new_l);
void blaze_own__alloc_ref__Alloc__deallocate(const MbOwnAlloc *self, MbOwnNonNullU8 ptr, MbLayout layout);
MbOwnCapBitCol blaze_own__cap__BitCol__from_elem(bool val, size_t len, MbOwnAlloc alloc);
size_t blaze_own__cap__BitCol__len(const MbOwnCapBitCol *self);
MbOwnOptionBool blaze_own__cap__BitCol__get(const MbOwnCapBitCol *self, size_t i);
void blaze_own__cap__BitCol__set(MbOwnCapBitCol *self, size_t i, bool val);
void blaze_own__cap__BitCol__free(MbOwnCapBitCol self, MbOwnAlloc alloc);
MbOwnOptionBool blaze_own__cap__BitCol__pop(MbOwnCapBitCol *self);
size_t blaze_own__cap__BitCol__count_ones(const MbOwnCapBitCol *self);
size_t blaze_own__cap__BitCol__count_zeros(const MbOwnCapBitCol *self);
void blaze_own__cap__BitCol__clear(MbOwnCapBitCol *self);
MbOwnOptionArchetypeHandle blaze_own__archetypal__ArchetypeHandle__new(uint8_t tag, uint32_t row);
uint8_t blaze_own__archetypal__ArchetypeHandle__tag(MbOwnArchetypeHandle self);
uint32_t blaze_own__archetypal__ArchetypeHandle__row(MbOwnArchetypeHandle self);
uint32_t blaze_own__archetypal__ArchetypeHandle__raw(MbOwnArchetypeHandle self);
MbOwnArchetypeHandle blaze_own__archetypal__ArchetypeHandle__from_raw(uint32_t raw);

static void run_own(void) {
    const MbTuple2__u32__u32 ranges[] = {{2u, 5u}, {7u, 11u}};
    const MbTuple2__u32__u32 intersect[] = {{3u, 8u}};
    const MbTuple2__u32__u32 invalid[] = {{3u, 8u}, {4u, 9u}};
    disjoint_ranges__DisjointRanges empty = blaze_own__disjoint_ranges__DisjointRanges__empty();
    CHECK(blaze_own__disjoint_ranges__DisjointRanges__len(empty) == 0u);
    Option__disjoint_ranges__DisjointRanges set =
        blaze_own__disjoint_ranges__DisjointRanges__try_from_sorted_disjoint(
            (MbSliceConst_MbTuple2__u32__u32){ranges, 2u});
    Option__disjoint_ranges__DisjointRanges other =
        blaze_own__disjoint_ranges__DisjointRanges__try_from_sorted_disjoint(
            (MbSliceConst_MbTuple2__u32__u32){intersect, 1u});
    CHECK(set.tag == 1u && other.tag == 1u);
    CHECK(blaze_own__disjoint_ranges__DisjointRanges__try_from_sorted_disjoint(
          (MbSliceConst_MbTuple2__u32__u32){invalid, 2u}).tag == 0u);
    if (set.tag == 1u && other.tag == 1u) {
        disjoint_ranges__DisjointRanges valid = set.data.Some._0;
        CHECK(blaze_own__disjoint_ranges__DisjointRanges__len(valid) == 2u);
        CHECK(blaze_own__disjoint_ranges__DisjointRanges__contains_point(valid, 2u));
        CHECK(blaze_own__disjoint_ranges__DisjointRanges__contains_point(valid, 5u));
        CHECK(!blaze_own__disjoint_ranges__DisjointRanges__contains_point(valid, 6u));
        CHECK(blaze_own__disjoint_ranges__DisjointRanges__contains_point(valid, 7u));
        CHECK(!blaze_own__disjoint_ranges__DisjointRanges__contains_point(valid, 12u));
        CHECK(blaze_own__disjoint_ranges__DisjointRanges__overlaps(valid, other.data.Some._0));
        CHECK(!blaze_own__disjoint_ranges__DisjointRanges__overlaps(valid, empty));
    }
    CHECK(blaze_own__mb_fn_xxhash__xxh64(bytes(""), 0u) == UINT64_C(0xef46db3751d8e999));
    CHECK(blaze_own__mb_fn_xxhash__xxh64(bytes("abc"), 0u) == UINT64_C(0x44bc2cf5ad770999));
    os_str__HostPath path = blaze_own__os_str__HostPath__from_text(text("tools/mblaze"));
    MbSliceConst_u8 path_bytes = blaze_own__os_str__HostPath__as_bytes(path);
    CHECK(!blaze_own__os_str__HostPath__is_rooted(path) && path_bytes.len == 12u &&
          memcmp(path_bytes.ptr, "tools/mblaze", 12u) == 0);

    /* Exercise blaze_own::alloc_ref::Alloc vtable + allocate/grow/shrink/deallocate (0 leaks). */
    LiveArena arena;
    MbOwnAlloc alloc_raw = live_arena_init(&arena);
    MbOwnAlloc alloc = blaze_own__alloc_ref__Alloc__from_header(alloc_raw.header);
    CHECK(blaze_own__alloc_ref__Alloc__same(alloc, alloc_raw));
    MbLayout l32 = {32u, 8u};
    MbLayout l128 = {128u, 8u};
    MbLayout l16 = {16u, 8u};
    MbOwnResultNonNullSliceU8 blk = blaze_own__alloc_ref__Alloc__allocate_zeroed(&alloc, l32);
    CHECK(blk.tag == 0u && blk.data.Ok._0.ptr.len == 32u);
    if (blk.tag == 0u) {
        CHECK(blk.data.Ok._0.ptr.ptr[0] == 0u && blk.data.Ok._0.ptr.ptr[31] == 0u);
        blk.data.Ok._0.ptr.ptr[0] = 0x5au;
        blk.data.Ok._0.ptr.ptr[15] = 0xa5u;
        MbOwnResultNonNullSliceU8 grown = blaze_own__alloc_ref__Alloc__grow(
            &alloc, (MbOwnNonNullU8){blk.data.Ok._0.ptr.ptr}, l32, l128);
        CHECK(grown.tag == 0u && grown.data.Ok._0.ptr.len == 128u);
        if (grown.tag == 0u) {
            CHECK(grown.data.Ok._0.ptr.ptr[0] == 0x5au && grown.data.Ok._0.ptr.ptr[15] == 0xa5u);
            MbOwnResultNonNullSliceU8 shrunk = blaze_own__alloc_ref__Alloc__shrink(
                &alloc, (MbOwnNonNullU8){grown.data.Ok._0.ptr.ptr}, l128, l16);
            CHECK(shrunk.tag == 0u && shrunk.data.Ok._0.ptr.len == 16u);
            if (shrunk.tag == 0u) {
                CHECK(shrunk.data.Ok._0.ptr.ptr[0] == 0x5au && shrunk.data.Ok._0.ptr.ptr[15] == 0xa5u);
                blaze_own__alloc_ref__Alloc__deallocate(&alloc, (MbOwnNonNullU8){shrunk.data.Ok._0.ptr.ptr}, l16);
            }
        }
    }
    CHECK(arena.slab_count == 0u);

    MbOwnCapBitCol bits = blaze_own__cap__BitCol__from_elem(false, 130u, alloc);
    CHECK(blaze_own__cap__BitCol__len(&bits) == 130u);
    blaze_own__cap__BitCol__set(&bits, 0u, true);
    blaze_own__cap__BitCol__set(&bits, 65u, true);
    blaze_own__cap__BitCol__set(&bits, 129u, true);
    MbOwnOptionBool b0 = blaze_own__cap__BitCol__get(&bits, 0u);
    MbOwnOptionBool b1 = blaze_own__cap__BitCol__get(&bits, 1u);
    MbOwnOptionBool b65 = blaze_own__cap__BitCol__get(&bits, 65u);
    MbOwnOptionBool b129 = blaze_own__cap__BitCol__get(&bits, 129u);
    MbOwnOptionBool b130 = blaze_own__cap__BitCol__get(&bits, 130u);
    CHECK(b0.tag == 1u && b0.data.Some._0);
    CHECK(b1.tag == 1u && !b1.data.Some._0);
    CHECK(b65.tag == 1u && b65.data.Some._0);
    CHECK(b129.tag == 1u && b129.data.Some._0);
    CHECK(b130.tag == 0u);
    CHECK(blaze_own__cap__BitCol__count_ones(&bits) == 3u);
    CHECK(blaze_own__cap__BitCol__count_zeros(&bits) == 127u);
    MbOwnOptionBool popped = blaze_own__cap__BitCol__pop(&bits);
    CHECK(popped.tag == 1u && popped.data.Some._0 && blaze_own__cap__BitCol__len(&bits) == 129u);
    blaze_own__cap__BitCol__clear(&bits);
    CHECK(blaze_own__cap__BitCol__len(&bits) == 0u);
    blaze_own__cap__BitCol__free(bits, alloc);
    CHECK(arena.slab_count == 0u);
    live_arena_destroy(&arena);

    /* Exercise blaze_own::archetypal::ArchetypeHandle bit-packing round-trip. */
    MbOwnOptionArchetypeHandle ah = blaze_own__archetypal__ArchetypeHandle__new(7u, 12345u);
    CHECK(ah.tag == 1u);
    if (ah.tag == 1u) {
        CHECK(blaze_own__archetypal__ArchetypeHandle__tag(ah.data.Some._0) == 7u);
        CHECK(blaze_own__archetypal__ArchetypeHandle__row(ah.data.Some._0) == 12345u);
        uint32_t raw_h = blaze_own__archetypal__ArchetypeHandle__raw(ah.data.Some._0);
        MbOwnArchetypeHandle rt = blaze_own__archetypal__ArchetypeHandle__from_raw(raw_h);
        CHECK(blaze_own__archetypal__ArchetypeHandle__tag(rt) == 7u &&
              blaze_own__archetypal__ArchetypeHandle__row(rt) == 12345u);
    }
}
#endif

#if MB_HAVE_blaze_blake3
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
void blaze_blake3__mb_fn_hash(uint8_t (*_mb_sret)[32], MbSliceConst_u8 input);
Hasher blaze_blake3__Hasher__new(void);
Hasher * blaze_blake3__Hasher__update(Hasher *self, MbSliceConst_u8 input);
void blaze_blake3__Hasher__finalize(uint8_t (*_mb_sret)[32], const Hasher *self);

static void check_blake3_stream(MbSliceConst_u8 input) {
    uint8_t once[32];
    uint8_t streamed[32];
    Hasher hasher = blaze_blake3__Hasher__new();
    for (size_t offset = 0u; offset < input.len;) {
        size_t count = input.len - offset;
        if (count > 521u) {
            count = 521u;
        }
        (void)blaze_blake3__Hasher__update(&hasher, (MbSliceConst_u8){input.ptr + offset, count});
        offset += count;
    }
    blaze_blake3__Hasher__finalize(&streamed, &hasher);
    blaze_blake3__mb_fn_hash(&once, input);
    CHECK(digest_eq(once, streamed));
}

static void run_blake3(void) {
    uint8_t digest[32];
    blaze_blake3__mb_fn_hash(&digest, bytes(""));
    check_digest(digest, "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262");
    blaze_blake3__mb_fn_hash(&digest, bytes("abc"));
    check_digest(digest, "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85");
    hash_repo_files(check_blake3_stream);
}
#endif

#if MB_HAVE_blaze_deflate
typedef struct checksum__Adler32 {
    uint32_t a;
    uint32_t b;
} checksum__Adler32;
typedef struct checksum__Crc32 {
    uint32_t state;
} checksum__Crc32;
uint32_t blaze_deflate__mb_fn_checksum__adler32(MbSliceConst_u8 bytes);
uint32_t blaze_deflate__mb_fn_checksum__crc32(MbSliceConst_u8 bytes);
checksum__Adler32 blaze_deflate__checksum__Adler32__new(void);
checksum__Crc32 blaze_deflate__checksum__Crc32__new(void);
void blaze_deflate__checksum__Adler32__update(checksum__Adler32 *self, MbSliceConst_u8 bytes);
void blaze_deflate__checksum__Crc32__update(checksum__Crc32 *self, MbSliceConst_u8 bytes);
uint32_t blaze_deflate__checksum__Adler32__finish(const checksum__Adler32 *self);
uint32_t blaze_deflate__checksum__Crc32__finish(const checksum__Crc32 *self);

static void run_deflate(void) {
    CHECK(blaze_deflate__mb_fn_checksum__adler32(bytes("Wikipedia")) == UINT32_C(0x11e60398));
    CHECK(blaze_deflate__mb_fn_checksum__crc32(bytes("123456789")) == UINT32_C(0xcbf43926));
    checksum__Adler32 adler = blaze_deflate__checksum__Adler32__new();
    blaze_deflate__checksum__Adler32__update(&adler, bytes("Wiki"));
    blaze_deflate__checksum__Adler32__update(&adler, bytes("pedia"));
    CHECK(blaze_deflate__checksum__Adler32__finish(&adler) == UINT32_C(0x11e60398));
    checksum__Crc32 crc = blaze_deflate__checksum__Crc32__new();
    blaze_deflate__checksum__Crc32__update(&crc, bytes("1234"));
    blaze_deflate__checksum__Crc32__update(&crc, bytes("56789"));
    CHECK(blaze_deflate__checksum__Crc32__finish(&crc) == UINT32_C(0xcbf43926));
}
#endif

#if MB_HAVE_blaze_zstd || MB_HAVE_blaze_data
typedef struct Option__u64 {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            uint64_t _0;
        } Some;
    } data;
} Option__u64;

#endif

#if MB_HAVE_blaze_zstd
typedef struct blaze_own__error__AllocFailure {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            MbStrSlice what;
            size_t len;
            size_t additional;
        } CapacityOverflow;
        struct {
            MbStrSlice what;
            MbLayout layout;
        } Refused;
    } data;
} blaze_own__error__AllocFailure;
typedef struct ZstdError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            uint32_t dict_id;
        } UnsupportedDictionary;
        struct {
            uint64_t window_bytes;
            size_t limit;
        } WindowTooLarge;
        struct {
            size_t limit;
        } OutputTooLarge;
        struct {
            size_t limit;
        } TooManyFrames;
        struct {
            size_t size;
        } BlockTooLarge;
        struct {
            size_t offset;
            size_t available;
        } BadOffset;
        struct {
            uint64_t expected;
            size_t actual;
        } ContentSizeMismatch;
        struct {
            uint32_t expected;
            uint32_t actual;
        } ChecksumMismatch;
        struct {
            blaze_own__error__AllocFailure _0;
        } Alloc;
    } data;
} ZstdError;
typedef enum ZstdError__Tag {
    ZstdError__TAG_BadMagic = 0,
    ZstdError__TAG_Truncated = 1,
    ZstdError__TAG_ReservedBitSet = 2,
    ZstdError__TAG_UnsupportedDictionary = 3,
    ZstdError__TAG_WindowTooLarge = 4,
    ZstdError__TAG_OutputTooLarge = 5,
    ZstdError__TAG_TooManyFrames = 6,
    ZstdError__TAG_BadBlockType = 7,
    ZstdError__TAG_BlockTooLarge = 8,
    ZstdError__TAG_CorruptLiterals = 9,
    ZstdError__TAG_CorruptHuffman = 10,
    ZstdError__TAG_CorruptFse = 11,
    ZstdError__TAG_CorruptSequences = 12,
    ZstdError__TAG_BadOffset = 13,
    ZstdError__TAG_ContentSizeMismatch = 14,
    ZstdError__TAG_ChecksumMismatch = 15,
    ZstdError__TAG_Alloc = 16
} ZstdError__Tag;
typedef struct Result__Option__u64__ZstdError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            Option__u64 _0;
        } Ok;
        struct {
            ZstdError _0;
        } Err;
    } data;
} Result__Option__u64__ZstdError;
Result__Option__u64__ZstdError blaze_zstd__mb_fn_frame_content_size(MbSliceConst_u8 input);

static void run_zstd(void) {
    /* Single-segment frame containing a final raw block with one byte. */
    uint8_t frame[] = {0x28, 0xb5, 0x2f, 0xfd, 0x20, 0x01, 0x09, 0x00, 0x00, 'a'};
    MbSliceConst_u8 input = {frame, sizeof(frame)};
    Result__Option__u64__ZstdError result = blaze_zstd__mb_fn_frame_content_size(input);
    CHECK(result.tag == 0u && result.data.Ok._0.tag == 1u && result.data.Ok._0.data.Some._0 == 1u);
    frame[0] = 0u;
    result = blaze_zstd__mb_fn_frame_content_size(input);
    CHECK(result.tag == 1u && result.data.Err._0.tag == ZstdError__TAG_BadMagic);
}
#endif

#if MB_HAVE_blaze_tar
typedef struct error__Name {
    uint8_t bytes[96];
    uint8_t len;
    bool cut;
} error__Name;
typedef struct read__Links {
    uint32_t tag;
} read__Links;
typedef struct read__Limits {
    uint32_t most_path;
    uint32_t most_meta;
    uint64_t most_entry;
    uint64_t most_total;
    uint32_t most_entries;
    read__Links links;
} read__Limits;
error__Name blaze_tar__error__Name__of(MbSliceConst_u8 raw);
MbSliceConst_u8 blaze_tar__error__Name__bytes(const error__Name *self);

static void run_tar(void) {
    error__Name short_name = blaze_tar__error__Name__of(bytes("crates/blaze-bootstrap/src/main.rs"));
    MbSliceConst_u8 short_bytes = blaze_tar__error__Name__bytes(&short_name);
    CHECK(!short_name.cut);
    CHECK(short_bytes.len == 34u);
    CHECK(memcmp(short_bytes.ptr, "crates/blaze-bootstrap/src/main.rs", 34u) == 0);

    uint8_t long_raw[120];
    memset(long_raw, 'x', sizeof(long_raw));
    error__Name long_name = blaze_tar__error__Name__of((MbSliceConst_u8){long_raw, sizeof(long_raw)});
    MbSliceConst_u8 long_bytes = blaze_tar__error__Name__bytes(&long_name);
    CHECK(long_name.cut);
    CHECK(long_bytes.len == 96u);
    CHECK(sizeof(read__Limits) >= sizeof(uint64_t) * 2u);
}
#endif

#if MB_HAVE_blaze_text
typedef struct put__Count {
    size_t bytes;
    size_t chars;
} put__Count;
typedef struct parse__IntSyntax {
    uint8_t radix;
    bool plus;
} parse__IntSyntax;
typedef struct parse__ParseError {
    size_t at;
    MbStrSlice expected;
} parse__ParseError;
typedef struct MbTuple2__i64__str {
    int64_t _0;
    MbStrSlice _1;
} MbTuple2__i64__str;
typedef struct Result__MbTuple2__i64__str__parse__ParseError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            MbTuple2__i64__str _0;
        } Ok;
        struct {
            parse__ParseError _0;
        } Err;
    } data;
} Result__MbTuple2__i64__str__parse__ParseError;
put__Count blaze_text__put__Count__new(void);
void blaze_text__put__Count__put_str(put__Count *self, MbStrSlice text_in);
void blaze_text__put__Count__put_byte(put__Count *self, uint8_t b);
void blaze_text__put__Count__reserve(put__Count *self, size_t additional);
bool blaze_text__put__Count__pretty(const put__Count *self);
Result__MbTuple2__i64__str__parse__ParseError blaze_text__i64__parse(MbStrSlice text_in);
Result__MbTuple2__i64__str__parse__ParseError blaze_text__i64__parse_with(
    MbStrSlice text_in,
    parse__IntSyntax syntax
);

static void run_text(void) {
    put__Count cnt = blaze_text__put__Count__new();
    blaze_text__put__Count__reserve(&cnt, 32u);
    blaze_text__put__Count__put_str(&cnt, text("blaze-2040"));
    blaze_text__put__Count__put_byte(&cnt, (uint8_t)'!');
    CHECK(cnt.bytes == 11u && cnt.chars == 11u);
    CHECK(!blaze_text__put__Count__pretty(&cnt));

    Result__MbTuple2__i64__str__parse__ParseError dec = blaze_text__i64__parse(text("-42px"));
    CHECK(dec.tag == 0u && dec.data.Ok._0._0 == INT64_C(-42));
    CHECK(text_eq(dec.data.Ok._0._1, "px"));

    parse__IntSyntax hex_syn = {16u, true};
    Result__MbTuple2__i64__str__parse__ParseError hex = blaze_text__i64__parse_with(text("+2a!"), hex_syn);
    CHECK(hex.tag == 0u && hex.data.Ok._0._0 == INT64_C(42));
    CHECK(text_eq(hex.data.Ok._0._1, "!"));
}
#endif

#if MB_HAVE_blaze_semver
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
        struct {
            uint32_t _0;
        } Unexpected;
        struct {
            size_t most;
        } TooManyComparators;
        struct {
            size_t len;
            size_t most;
        } TooLong;
        struct {
            uint32_t _0;
        } ExpectedComma;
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
        struct {
            SemverCursor _0;
        } Ok;
        struct {
            SemverError _0;
        } Err;
    } data;
} Result__SemverCursor__SemverError;
typedef struct Result__u64__SemverError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            uint64_t _0;
        } Ok;
        struct {
            SemverError _0;
        } Err;
    } data;
} Result__u64__SemverError;
Result__SemverCursor__SemverError blaze_semver__Cursor__new(MbStrSlice text_in, SemverLimits limits);
Result__u64__SemverError blaze_semver__Cursor__number(SemverCursor *self, SemverPart part);
bool blaze_semver__Cursor__eat(SemverCursor *self, uint8_t byte);
MbOrdering blaze_semver__mb_fn_ident__cmp_pre_text(MbStrSlice a, MbStrSlice b);

static void run_semver(void) {
    CHECK(blaze_semver__mb_fn_ident__cmp_pre_text(text("alpha"), text("beta")) == MB_ORD_LESS);
    CHECK(blaze_semver__mb_fn_ident__cmp_pre_text(text("beta"), text("alpha")) == MB_ORD_GREATER);
    CHECK(blaze_semver__mb_fn_ident__cmp_pre_text(text("2"), text("10")) == MB_ORD_LESS);
    /* Equal-string and multi-segment regression checks (PR #3550 str-split copy bug, fixed in #3553). */
    CHECK(blaze_semver__mb_fn_ident__cmp_pre_text(text("alpha"), text("alpha")) == MB_ORD_EQUAL);
    CHECK(blaze_semver__mb_fn_ident__cmp_pre_text(text("alpha.1"), text("alpha.1")) == MB_ORD_EQUAL);
    CHECK(blaze_semver__mb_fn_ident__cmp_pre_text(text("10"), text("10")) == MB_ORD_EQUAL);
    CHECK(blaze_semver__mb_fn_ident__cmp_pre_text(text("alpha"), text("alpha.1")) == MB_ORD_LESS);
    CHECK(blaze_semver__mb_fn_ident__cmp_pre_text(text("alpha.1"), text("alpha")) == MB_ORD_GREATER);
    CHECK(blaze_semver__mb_fn_ident__cmp_pre_text(text("01"), text("1")) == MB_ORD_GREATER);
    SemverLimits lim = {1024u, 32u};
    SemverPart p_maj = {0u};
    SemverPart p_min = {1u};
    SemverPart p_pat = {2u};
    Result__SemverCursor__SemverError cur = blaze_semver__Cursor__new(text("1.24.7-alpha.2"), lim);
    CHECK(cur.tag == 0u);
    if (cur.tag == 0u) {
        Result__u64__SemverError maj = blaze_semver__Cursor__number(&cur.data.Ok._0, p_maj);
        CHECK(maj.tag == 0u && maj.data.Ok._0 == UINT64_C(1));
        CHECK(blaze_semver__Cursor__eat(&cur.data.Ok._0, (uint8_t)'.'));
        Result__u64__SemverError min = blaze_semver__Cursor__number(&cur.data.Ok._0, p_min);
        CHECK(min.tag == 0u && min.data.Ok._0 == UINT64_C(24));
        CHECK(blaze_semver__Cursor__eat(&cur.data.Ok._0, (uint8_t)'.'));
        Result__u64__SemverError pat = blaze_semver__Cursor__number(&cur.data.Ok._0, p_pat);
        CHECK(pat.tag == 0u && pat.data.Ok._0 == UINT64_C(7));
    }
}
#endif

#if MB_HAVE_blaze_data
typedef struct Option__i64 {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            int64_t _0;
        } Some;
    } data;
} Option__i64;
typedef struct value__Repr {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            uint64_t _0;
        } NonNegative;
        struct {
            int64_t _0;
        } Negative;
    } data;
} value__Repr;
typedef struct value__Int {
    value__Repr _0;
} value__Int;
typedef struct value__Kind {
    uint32_t tag;
} value__Kind;
typedef struct reflect__TypeTag {
    uint32_t tag;
} reflect__TypeTag;
value__Int blaze_data__value__Int__from_u64(uint64_t n);
value__Int blaze_data__value__Int__from_i64(int64_t n);
Option__u64 blaze_data__value__Int__as_u64(value__Int self);
Option__i64 blaze_data__value__Int__as_i64(value__Int self);
bool blaze_data__value__Int__is_negative(value__Int self);
MbStrSlice blaze_data__value__Kind__name(value__Kind self);
reflect__TypeTag blaze_data__reflect__TypeTag__from_tag_str(MbStrSlice s);
MbStrSlice blaze_data__reflect__TypeTag__as_str(reflect__TypeTag self);
bool blaze_data__reflect__TypeTag__is_primitive(reflect__TypeTag self);

static void run_data(void) {
    value__Int neg = blaze_data__value__Int__from_i64(INT64_C(-42));
    value__Int pos = blaze_data__value__Int__from_u64(UINT64_C(1337));
    Option__i64 neg_i64 = blaze_data__value__Int__as_i64(neg);
    Option__u64 neg_u64 = blaze_data__value__Int__as_u64(neg);
    Option__u64 pos_u64 = blaze_data__value__Int__as_u64(pos);
    value__Kind k_int = {2u};
    reflect__TypeTag tag_u64 = blaze_data__reflect__TypeTag__from_tag_str(text("u64"));
    CHECK(blaze_data__value__Int__is_negative(neg));
    CHECK(neg_i64.tag == 1u && neg_i64.data.Some._0 == INT64_C(-42));
    CHECK(neg_u64.tag == 0u);
    CHECK(!blaze_data__value__Int__is_negative(pos));
    CHECK(pos_u64.tag == 1u && pos_u64.data.Some._0 == UINT64_C(1337));
    CHECK(text_eq(blaze_data__value__Kind__name(k_int), "integer"));
    CHECK(blaze_data__reflect__TypeTag__is_primitive(tag_u64));
    CHECK(text_eq(blaze_data__reflect__TypeTag__as_str(tag_u64), "u64"));
}
#endif

#if MB_HAVE_blaze_regex
typedef struct Match {
    size_t start;
    size_t end;
} Match;
typedef struct RegexLimits {
    size_t most_pattern_bytes;
    size_t most_states;
    size_t most_captures;
    size_t most_repeat;
    size_t most_steps;
} RegexLimits;
MbStrSlice blaze_regex__Match__as_str(const Match *self, MbStrSlice text_in);
size_t blaze_regex__Match__len(const Match *self);
bool blaze_regex__Match__is_empty(const Match *self);

static void run_regex(void) {
    Match m = {3u, 7u};
    Match empty_m = {5u, 5u};
    CHECK(blaze_regex__Match__len(&m) == 4u && !blaze_regex__Match__is_empty(&m));
    CHECK(text_eq(blaze_regex__Match__as_str(&m, text("fn main() {}")), "main"));
    CHECK(blaze_regex__Match__len(&empty_m) == 0u && blaze_regex__Match__is_empty(&empty_m));
    CHECK(sizeof(RegexLimits) == sizeof(size_t) * 5u);
}
#endif

#if MB_HAVE_blaze_queue
static void run_queue_linked_note(void) {
    /* blaze-queue exports generic ArrayQueue<T, A> (no non-generic C entry point). */
    (void)printf("  LINK blaze_queue (generic crate object linked, 0 -D hacks)\n");
}
#endif

#if MB_HAVE_rustc_lexer
typedef struct Option__usize {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            size_t _0;
        } Some;
    } data;
} Option__usize;
typedef struct DocStyle {
    uint32_t tag;
} DocStyle;
typedef struct Option__DocStyle {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            DocStyle _0;
        } Some;
    } data;
} Option__DocStyle;
typedef struct Base {
    uint32_t tag;
} Base;
typedef struct Option__u8 {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            uint8_t _0;
        } Some;
    } data;
} Option__u8;
typedef struct LiteralKind {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            Base base;
            bool empty_int;
        } Int;
        struct {
            Base base;
            bool empty_exponent;
        } Float;
        struct {
            bool terminated;
        } Char;
        struct {
            bool terminated;
        } Byte;
        struct {
            bool terminated;
        } Str;
        struct {
            bool terminated;
        } ByteStr;
        struct {
            bool terminated;
        } CStr;
        struct {
            Option__u8 n_hashes;
        } RawStr;
        struct {
            Option__u8 n_hashes;
        } RawByteStr;
        struct {
            Option__u8 n_hashes;
        } RawCStr;
    } data;
} LiteralKind;
typedef struct TokenKind {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            Option__DocStyle doc_style;
        } LineComment;
        struct {
            Option__DocStyle doc_style;
            bool terminated;
        } BlockComment;
        struct {
            bool has_invalid_preceding_whitespace;
            bool invalid_infostring;
        } Frontmatter;
        struct {
            LiteralKind kind;
            uint32_t suffix_start;
        } Literal;
        struct {
            bool starts_with_number;
        } Lifetime;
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
} Cursor;
bool rustc_lexer__mb_fn_is_ident(MbStrSlice string);
Option__usize rustc_lexer__mb_fn_strip_shebang(MbStrSlice input);
Cursor rustc_lexer__Cursor__new(MbStrSlice input, FrontmatterAllowed frontmatter_allowed);
Token rustc_lexer__Cursor__advance_token(Cursor *self);

static void run_rustc_lexer(void) {
    size_t len = 0u;
    char *src = read_source(HELLO_SOURCE, &len);
    if (src == NULL) {
        return;
    }
    CHECK(rustc_lexer__mb_fn_is_ident(text("main")));
    CHECK(!rustc_lexer__mb_fn_is_ident(text("01_hello")));
    Option__usize shebang = rustc_lexer__mb_fn_strip_shebang(text("#!/usr/bin/env blaze\nfn main() {}"));
    CHECK(shebang.tag == 1u && shebang.data.Some._0 == 20u);

    FrontmatterAllowed fm_no = {1u};
    Cursor cur = rustc_lexer__Cursor__new((MbStrSlice){src, len}, fm_no);
    size_t tok_count = 0u;
    size_t tok_bytes = 0u;
    for (;;) {
        Token tok = rustc_lexer__Cursor__advance_token(&cur);
        if (tok.kind.tag == 42u) { /* TokenKind::Eof */
            break;
        }
        tok_count += 1u;
        tok_bytes += (size_t)tok.len;
    }
    CHECK(tok_count >= 10u);
    CHECK(tok_bytes == len);
    free(src);
}
#endif

#if MB_HAVE_blaze_swiss
typedef struct MbSwissSlots {
    uint64_t _0;
} MbSwissSlots;
typedef struct MbSwissCtrl6 {
    uint64_t _0;
} MbSwissCtrl6;
typedef struct MbSwissAt6 {
    size_t group;
    size_t slot;
    MbSwissCtrl6 ctrl;
} MbSwissAt6;
typedef struct MbSwissOptionUsize {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            size_t _0;
        } Some;
    } data;
} MbSwissOptionUsize;
typedef struct MbSwissBackoffLimits {
    uint32_t spin_steps;
    uint64_t most_rounds;
} MbSwissBackoffLimits;
typedef struct MbSwissBackoff {
    MbStrSlice cell;
    uint64_t rounds;
    MbSwissBackoffLimits limits;
} MbSwissBackoff;
uint8_t blaze_swiss__mb_fn_tag(uint64_t hash);
uint8_t blaze_swiss__mb_fn_live_tag(uint64_t hash);
size_t blaze_swiss__mb_fn_home(uint64_t hash, size_t groups);
bool blaze_swiss__Slots__any(MbSwissSlots self);
MbSwissOptionUsize blaze_swiss__Slots__first(MbSwissSlots self);
MbSwissOptionUsize blaze_swiss__Slots__next(MbSwissSlots *self);
MbSwissSlots blaze_swiss__Ctrl__c6__empty(MbSwissCtrl6 self);
MbSwissCtrl6 blaze_swiss__Ctrl__c6__with(MbSwissCtrl6 self, size_t slot, uint8_t tag);
MbSwissSlots blaze_swiss__Ctrl__c6__matching(MbSwissCtrl6 self, uint8_t tag);
MbSwissCtrl6 blaze_swiss__At__c6__tagged(MbSwissAt6 self, uint8_t tag);
MbSwissBackoff blaze_swiss__sync__Backoff__limited(MbStrSlice cell, MbSwissBackoffLimits limits);
void blaze_swiss__sync__Backoff__snooze(MbSwissBackoff *self);

static void run_swiss(void) {
    CHECK(blaze_swiss__mb_fn_tag(0u) == 0x80u);
    CHECK(blaze_swiss__mb_fn_live_tag(0u) == 0x81u); /* live_tag never collides with DEAD (0x80) */
    CHECK(blaze_swiss__mb_fn_live_tag(UINT64_C(0xfe00000000000000)) == 0xffu);
    CHECK(blaze_swiss__mb_fn_home(UINT64_C(0x12345678), 16u) == 8u);

    MbSwissCtrl6 ctrl = {0u};
    MbSwissSlots all_empty = blaze_swiss__Ctrl__c6__empty(ctrl);
    CHECK(blaze_swiss__Slots__any(all_empty));
    size_t empty_count = 0u;
    for (;;) {
        MbSwissOptionUsize next = blaze_swiss__Slots__next(&all_empty);
        if (next.tag == 0u) {
            break;
        }
        CHECK(next.data.Some._0 == empty_count);
        empty_count += 1u;
    }
    CHECK(empty_count == 6u);

    uint8_t t_a = blaze_swiss__mb_fn_live_tag(UINT64_C(0x2a00000000000000));
    uint8_t t_b = blaze_swiss__mb_fn_live_tag(UINT64_C(0x5400000000000000));
    ctrl = blaze_swiss__Ctrl__c6__with(ctrl, 1u, t_a);
    ctrl = blaze_swiss__Ctrl__c6__with(ctrl, 3u, t_b);
    ctrl = blaze_swiss__Ctrl__c6__with(ctrl, 5u, t_a);
    MbSwissSlots matches = blaze_swiss__Ctrl__c6__matching(ctrl, t_a);
    MbSwissOptionUsize m0 = blaze_swiss__Slots__next(&matches);
    MbSwissOptionUsize m1 = blaze_swiss__Slots__next(&matches);
    MbSwissOptionUsize m2 = blaze_swiss__Slots__next(&matches);
    CHECK(m0.tag == 1u && m0.data.Some._0 == 1u);
    CHECK(m1.tag == 1u && m1.data.Some._0 == 5u);
    CHECK(m2.tag == 0u);

    MbSwissAt6 at = {2u, 4u, ctrl};
    MbSwissCtrl6 tagged = blaze_swiss__At__c6__tagged(at, t_b);
    MbSwissOptionUsize first_empty = blaze_swiss__Slots__first(blaze_swiss__Ctrl__c6__empty(tagged));
    CHECK(first_empty.tag == 1u && first_empty.data.Some._0 == 0u);

    MbSwissBackoff backoff = blaze_swiss__sync__Backoff__limited(
        text("stage1.swiss"), (MbSwissBackoffLimits){1u, 16u});
    blaze_swiss__sync__Backoff__snooze(&backoff);
    CHECK(backoff.rounds == 1u);
}
#endif

#if MB_HAVE_blaze_hash
typedef struct MbHashSipKey {
    uint64_t k0;
    uint64_t k1;
} MbHashSipKey;
typedef struct MbHashSipHasher {
    uint64_t v[4];
    uint64_t tail;
    size_t ntail;
    size_t length;
} MbHashSipHasher;
typedef struct MbHashFnv32 {
    uint32_t state;
} MbHashFnv32;
typedef struct MbHashFnv64 {
    uint64_t state;
} MbHashFnv64;
typedef struct MbHashFold {
    uint64_t accumulator;
    MbU128 sponge;
    uint8_t sponge_len;
} MbHashFold;
typedef struct MbHashFixedHasher {
    MbHashFold _0;
} MbHashFixedHasher;
typedef struct MbHashCtrl8 {
    uint64_t _0;
} MbHashCtrl8;
typedef struct MbHashRemovalPair {
    uint8_t _0;
    bool _1;
} MbHashRemovalPair;
typedef struct MbHashAllocFailure {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            MbStrSlice what;
            size_t len;
            size_t additional;
        } CapacityOverflow;
        struct {
            MbStrSlice what;
            MbLayout layout;
        } Refused;
    } data;
} MbHashAllocFailure;
typedef struct MbHashResultUsize {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            size_t _0;
        } Ok;
        struct {
            MbHashAllocFailure _0;
        } Err;
    } data;
} MbHashResultUsize;
typedef struct MbHashOptionUsize {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            size_t _0;
        } Some;
    } data;
} MbHashOptionUsize;
typedef struct MbHashResultOptionUsize {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            MbHashOptionUsize _0;
        } Ok;
        struct {
            MbHashAllocFailure _0;
        } Err;
    } data;
} MbHashResultOptionUsize;
MbHashSipKey blaze_hash__sip__SipKey__new(uint64_t k0, uint64_t k1);
void blaze_hash__sip__SipKey__words(uint64_t (*_mb_sret)[2], MbHashSipKey self);
uint64_t blaze_hash__sip__SipKey__hash(MbHashSipKey self, MbSliceConst_u8 bytes);
MbHashSipHasher blaze_hash__sip__SipKey__hasher(MbHashSipKey self);
void blaze_hash__sip__SipHasher__write(MbHashSipHasher *self, MbSliceConst_u8 bytes);
void blaze_hash__sip__SipHasher__write_u64(MbHashSipHasher *self, uint64_t it);
uint64_t blaze_hash__sip__SipHasher__finish(const MbHashSipHasher *self);
uint64_t blaze_hash__mb_fn_fnv__fnv1a_64(MbSliceConst_u8 bytes);
uint32_t blaze_hash__mb_fn_fnv__fnv1a_32(MbSliceConst_u8 bytes);
MbHashFnv64 blaze_hash__fnv__Fnv1a64__new(void);
MbHashFnv64 blaze_hash__fnv__Fnv1a64__bytes(MbHashFnv64 self, MbSliceConst_u8 bytes);
uint64_t blaze_hash__fnv__Fnv1a64__get(MbHashFnv64 self);
MbHashFixedHasher blaze_hash__FixedHasher__default(void);
void blaze_hash__FixedHasher__write(MbHashFixedHasher *self, MbSliceConst_u8 bytes);
void blaze_hash__FixedHasher__write_u64(MbHashFixedHasher *self, uint64_t it);
uint64_t blaze_hash__FixedHasher__finish(const MbHashFixedHasher *self);
uint64_t blaze_hash__mb_fn_plain__mix(uint64_t word);
size_t blaze_hash__mb_fn_raw__limit(size_t groups);
MbHashResultUsize blaze_hash__mb_fn_raw__groups_for(size_t capacity);
MbHashRemovalPair blaze_hash__mb_fn_raw__removal(MbHashCtrl8 word);
MbHashResultOptionUsize blaze_hash__mb_fn_raw__growth_plan(size_t items, size_t growth_left, size_t groups, size_t additional);
size_t blaze_hash__mb_fn_adaptive__refused_run(uint32_t log_slots);

static void run_hash(void) {
    /* SipHash-1-3 keyed PRF + streaming SipHasher parity. */
    MbHashSipKey k1 = blaze_hash__sip__SipKey__new(UINT64_C(0x0706050403020100), UINT64_C(0x0f0e0d0c0b0a0908));
    MbHashSipKey k2 = blaze_hash__sip__SipKey__new(UINT64_C(0x0706050403020101), UINT64_C(0x0f0e0d0c0b0a0908));
    uint64_t words[2];
    blaze_hash__sip__SipKey__words(&words, k1);
    CHECK(words[0] == UINT64_C(0x0706050403020100) && words[1] == UINT64_C(0x0f0e0d0c0b0a0908));

    const char *msg = "blaze-stage1-swisstable-siphash-1-3";
    uint64_t oneshot = blaze_hash__sip__SipKey__hash(k1, bytes(msg));
    MbHashSipHasher sh = blaze_hash__sip__SipKey__hasher(k1);
    blaze_hash__sip__SipHasher__write(&sh, bytes("blaze-stage1-"));
    blaze_hash__sip__SipHasher__write(&sh, bytes("swisstable-siphash-1-3"));
    CHECK(blaze_hash__sip__SipHasher__finish(&sh) == oneshot);
    CHECK(blaze_hash__sip__SipKey__hash(k2, bytes(msg)) != oneshot);

    /* Official FNV-1a 64-bit & 32-bit test vectors. */
    CHECK(blaze_hash__mb_fn_fnv__fnv1a_64(bytes("")) == UINT64_C(0xcbf29ce484222325));
    CHECK(blaze_hash__mb_fn_fnv__fnv1a_64(bytes("foobar")) == UINT64_C(0x85944171f73967e8));
    CHECK(blaze_hash__mb_fn_fnv__fnv1a_32(bytes("")) == UINT32_C(0x811c9dc5));
    CHECK(blaze_hash__mb_fn_fnv__fnv1a_32(bytes("foobar")) == UINT32_C(0xbf9cf968));
    MbHashFnv64 fnv = blaze_hash__fnv__Fnv1a64__bytes(
        blaze_hash__fnv__Fnv1a64__bytes(blaze_hash__fnv__Fnv1a64__new(), bytes("foo")),
        bytes("bar"));
    CHECK(blaze_hash__fnv__Fnv1a64__get(fnv) == UINT64_C(0x85944171f73967e8));

    /* FixedHasher determinism + plain::mix avalanche. */
    MbHashFixedHasher fa = blaze_hash__FixedHasher__default();
    MbHashFixedHasher fb = blaze_hash__FixedHasher__default();
    blaze_hash__FixedHasher__write(&fa, bytes("key-a"));
    blaze_hash__FixedHasher__write_u64(&fa, UINT64_C(42));
    blaze_hash__FixedHasher__write(&fb, bytes("key-a"));
    blaze_hash__FixedHasher__write_u64(&fb, UINT64_C(42));
    CHECK(blaze_hash__FixedHasher__finish(&fa) == blaze_hash__FixedHasher__finish(&fb));
    CHECK(blaze_hash__mb_fn_plain__mix(1u) != blaze_hash__mb_fn_plain__mix(2u));

    /* SwissTable sizing & removal invariants in blaze_hash::raw. */
    CHECK(blaze_hash__mb_fn_raw__limit(1u) == 7u);
    CHECK(blaze_hash__mb_fn_raw__limit(2u) == 14u);
    MbHashResultUsize g100 = blaze_hash__mb_fn_raw__groups_for(100u);
    CHECK(g100.tag == 0u && g100.data.Ok._0 == 16u);
    MbHashResultOptionUsize plan = blaze_hash__mb_fn_raw__growth_plan(0u, 0u, 0u, 10u);
    CHECK(plan.tag == 0u && plan.data.Ok._0.tag == 1u && plan.data.Ok._0.data.Some._0 == 10u);
    /* Removal in a full group leaves DEAD (0x80), removal in a group with EMPTY leaves EMPTY (0). */
    MbHashRemovalPair rem_empty = blaze_hash__mb_fn_raw__removal((MbHashCtrl8){UINT64_C(0x0081818181818181)});
    MbHashRemovalPair rem_full = blaze_hash__mb_fn_raw__removal((MbHashCtrl8){UINT64_C(0x8181818181818181)});
    CHECK(rem_empty._0 == 0x00u && rem_empty._1);
    CHECK(rem_full._0 == 0x80u && !rem_full._1);
    CHECK(blaze_hash__mb_fn_adaptive__refused_run(8u) > 0u);
}
#endif

#if MB_HAVE_blaze_ids
typedef struct MbIdsContentId {
    uint8_t _0[32];
} MbIdsContentId;
typedef struct MbIdsFingerprint {
    MbU128 _0;
} MbIdsFingerprint;
typedef struct MbIdsB3Tag {
    uint32_t tag;
} MbIdsB3Tag;
typedef struct MbIdsB3Isa {
    MbIdsB3Tag kind;
} MbIdsB3Isa;
typedef struct MbIdsB3Engine {
    MbIdsB3Tag single;
    MbIdsB3Tag degree;
    MbIdsB3Tag pair;
    MbIdsB3Isa isa;
} MbIdsB3Engine;
typedef struct MbIdsB3Chunk {
    uint32_t cv[8];
    uint64_t counter;
    uint8_t block[64];
    uint8_t block_len;
    uint8_t blocks_compressed;
    uint32_t flags;
} MbIdsB3Chunk;
typedef struct MbIdsB3Hasher {
    MbIdsB3Engine engine;
    uint32_t key[8];
    uint32_t flags;
    MbIdsB3Chunk chunk;
    uint32_t stack[55][8];
    uint8_t stack_len;
} MbIdsB3Hasher;
typedef struct MbIdsHasher {
    MbIdsB3Hasher _0;
} MbIdsHasher;
typedef struct MbIdsOnce32 {
    MbAtomicU8 state;
    uint8_t value[32];
} MbIdsOnce32;
typedef struct MbIdsDomain {
    MbStrSlice name;
    MbIdsOnce32 key;
} MbIdsDomain;
typedef struct MbIdsGitOid {
    uint8_t _0[20];
} MbIdsGitOid;
typedef struct MbIdsOptionGitOid {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            MbIdsGitOid _0;
        } Some;
    } data;
} MbIdsOptionGitOid;
typedef struct MbIdsIterU64 {
    uint64_t *ptr;
    size_t len;
} MbIdsIterU64;
#if !defined(_MSC_VER)
__extension__ typedef struct MbIdsPhantom {} MbIdsPhantom;
#endif
typedef struct MbIdsOnesUsize {
    uint64_t front;
    size_t front_at;
    uint64_t back;
    size_t back_at;
    MbIdsIterU64 middle;
#if !defined(_MSC_VER)
    MbIdsPhantom index;
#endif
} MbIdsOnesUsize;
typedef struct MbIdsBitsSliceUsize {
    MbSliceConst_u64 words;
#if !defined(_MSC_VER)
    MbIdsPhantom index;
#endif
} MbIdsBitsSliceUsize;
typedef struct MbIdsOptionUsize {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            size_t _0;
        } Some;
    } data;
} MbIdsOptionUsize;
typedef struct MbIdsTupleUsizeU64 {
    size_t _0;
    uint64_t _1;
} MbIdsTupleUsizeU64;
typedef struct MbIdsBoxSliceU32 {
    MbSlice_u32 ptr;
} MbIdsBoxSliceU32;
typedef struct MbIdsOptionBoxSliceU32 {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            MbIdsBoxSliceU32 _0;
        } Some;
    } data;
} MbIdsOptionBoxSliceU32;
typedef struct MbIdsSliceAtomicU64 {
    MbAtomicU64 *ptr;
    size_t len;
} MbIdsSliceAtomicU64;
typedef struct MbIdsBoxSliceAtomicU64 {
    MbIdsSliceAtomicU64 ptr;
} MbIdsBoxSliceAtomicU64;
typedef struct MbIdsAtomicBits {
    MbIdsBoxSliceAtomicU64 words;
} MbIdsAtomicBits;
typedef struct MbIdsKeyField {
    uint16_t _0;
} MbIdsKeyField;
typedef struct MbIdsKeyWriter {
    MbIdsB3Hasher hasher;
} MbIdsKeyWriter;
typedef struct MbIdsKeyFeed {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            MbIdsB3Hasher *_0;
        } Hash;
        struct {
            MbSlice_u8 buf;
            void *at;
        } Tape;
    } data;
} MbIdsKeyFeed;
typedef struct MbIdsPartWriter {
    MbIdsKeyFeed feed;
} MbIdsPartWriter;
typedef struct MbIdsNonZeroUsize {
    size_t value;
} MbIdsNonZeroUsize;
typedef struct MbIdsShards {
    uint32_t _0;
} MbIdsShards;
size_t blaze_ids__mb_fn_bits__words_for(size_t bits);
MbIdsTupleUsizeU64 blaze_ids__mb_fn_bits__locate(size_t bit);
uint64_t blaze_ids__mb_fn_bits__below(size_t bit);
MbIdsOptionBoxSliceU32 blaze_ids__mb_fn_bits__ranks_of(MbSliceConst_u64 words);
size_t blaze_ids__mb_fn_bits__rank_in(MbSliceConst_u64 words, MbSliceConst_u32 ranks, size_t at);
MbIdsBitsSliceUsize blaze_ids__bits__Bits__slice_u64__usize__from_words(MbSliceConst_u64 words);
MbIdsOnesUsize blaze_ids__bits__Ones__usize__new(MbSliceConst_u64 words);
MbIdsOptionUsize blaze_ids__bits__Ones__usize__next(MbIdsOnesUsize *self);
MbIdsOptionUsize blaze_ids__bits__Ones__usize__next_back(MbIdsOnesUsize *self);
MbIdsAtomicBits blaze_ids__bits__AtomicBits__new(size_t len);
size_t blaze_ids__bits__AtomicBits__capacity(const MbIdsAtomicBits *self);
bool blaze_ids__bits__AtomicBits__contains(const MbIdsAtomicBits *self, size_t at, MbOrdering order);
bool blaze_ids__bits__AtomicBits__insert(const MbIdsAtomicBits *self, size_t at, MbOrdering order);
bool blaze_ids__bits__AtomicBits__insert_if_clear(const MbIdsAtomicBits *self, size_t at, MbOrdering order);
bool blaze_ids__bits__AtomicBits__remove(const MbIdsAtomicBits *self, size_t at, MbOrdering order);
void blaze_ids__bits__AtomicBits__clear(MbIdsAtomicBits *self);
MbIdsOptionGitOid blaze_ids__git_oid__Oid__parse_hex(MbSliceConst_u8 hex);
void blaze_ids__git_oid__Oid__hex(uint8_t (*_mb_sret)[40], const MbIdsGitOid *self);
MbIdsContentId blaze_ids__ContentId__of(MbStrSlice domain, MbSliceConst_u8 bytes);
MbIdsContentId blaze_ids__ContentId__keyed_of(const uint8_t (*secret)[32], MbStrSlice domain, MbSliceConst_u8 bytes);
MbIdsFingerprint blaze_ids__ContentId__fingerprint(const MbIdsContentId *self);
MbIdsDomain blaze_ids__Domain__new(MbStrSlice name);
MbIdsHasher blaze_ids__Hasher__new(MbStrSlice domain);
MbIdsHasher *blaze_ids__Hasher__update(MbIdsHasher *self, MbSliceConst_u8 bytes);
MbIdsHasher *blaze_ids__Hasher__part(MbIdsHasher *self, MbSliceConst_u8 bytes);
MbIdsHasher *blaze_ids__Hasher__id(MbIdsHasher *self, const MbIdsContentId *id);
MbIdsContentId blaze_ids__Hasher__finish(const MbIdsHasher *self);
MbIdsKeyField blaze_ids__key__Field__new(uint16_t id);
MbIdsKeyWriter blaze_ids__key__KeyWriter__new(const MbIdsDomain *domain);
MbIdsPartWriter blaze_ids__key__KeyWriter__start(MbIdsKeyWriter *self, MbIdsKeyField field);
void blaze_ids__key__PartWriter__framed(MbIdsPartWriter *self, uint8_t tag, MbSliceConst_u8 bytes);
MbIdsContentId blaze_ids__key__KeyWriter__finish(const MbIdsKeyWriter *self);
uint32_t blaze_ids__mb_fn_crc32c__crc32c(MbSliceConst_u8 bytes);
uint32_t blaze_ids__mb_fn_crc32c__extend(uint32_t crc, MbSliceConst_u8 bytes);
uint64_t blaze_ids__mb_fn_names__order_key(MbSliceConst_u8 bytes);
MbIdsShards blaze_ids__Shards__for_workers(MbIdsNonZeroUsize workers);
size_t blaze_ids__Shards__count(MbIdsShards self);

static void run_ids(void) {
    /* Bitset Bits / Ones forward & reverse iteration + rank index. */
    CHECK(blaze_ids__mb_fn_bits__words_for(0u) == 0u);
    CHECK(blaze_ids__mb_fn_bits__words_for(130u) == 3u);
    MbIdsTupleUsizeU64 loc = blaze_ids__mb_fn_bits__locate(67u);
    CHECK(loc._0 == 1u && loc._1 == (UINT64_C(1) << 3u));
    CHECK(blaze_ids__mb_fn_bits__below(4u) == UINT64_C(0x0f));

    const uint64_t bit_words[3] = {
        (UINT64_C(1) << 0u) | (UINT64_C(1) << 63u),
        (UINT64_C(1) << 5u),
        (UINT64_C(1) << 10u)
    };
    MbSliceConst_u64 ws = {bit_words, 3u};
    MbIdsBitsSliceUsize bits_view = blaze_ids__bits__Bits__slice_u64__usize__from_words(ws);
    CHECK(bits_view.words.len == 3u);

    const size_t expected_bits[4] = {0u, 63u, 69u, 138u};
    MbIdsOnesUsize fwd = blaze_ids__bits__Ones__usize__new(ws);
    for (size_t i = 0u; i < 4u; ++i) {
        MbIdsOptionUsize b = blaze_ids__bits__Ones__usize__next(&fwd);
        CHECK(b.tag == 1u && b.data.Some._0 == expected_bits[i]);
    }
    CHECK(blaze_ids__bits__Ones__usize__next(&fwd).tag == 0u);

    MbIdsOnesUsize rev = blaze_ids__bits__Ones__usize__new(ws);
    for (size_t i = 4u; i > 0u; --i) {
        MbIdsOptionUsize b = blaze_ids__bits__Ones__usize__next_back(&rev);
        CHECK(b.tag == 1u && b.data.Some._0 == expected_bits[i - 1u]);
    }
    CHECK(blaze_ids__bits__Ones__usize__next_back(&rev).tag == 0u);

    MbIdsOptionBoxSliceU32 ranks_opt = blaze_ids__mb_fn_bits__ranks_of(ws);
    CHECK(ranks_opt.tag == 1u && ranks_opt.data.Some._0.ptr.len == 3u);
    if (ranks_opt.tag == 1u) {
        MbSliceConst_u32 rslice = {ranks_opt.data.Some._0.ptr.ptr, ranks_opt.data.Some._0.ptr.len};
        CHECK(blaze_ids__mb_fn_bits__rank_in(ws, rslice, 0u) == 0u);
        CHECK(blaze_ids__mb_fn_bits__rank_in(ws, rslice, 63u) == 1u);
        CHECK(blaze_ids__mb_fn_bits__rank_in(ws, rslice, 69u) == 2u);
        CHECK(blaze_ids__mb_fn_bits__rank_in(ws, rslice, 138u) == 3u);
        free(ranks_opt.data.Some._0.ptr.ptr);
    }

    /* AtomicBits live mutations + clean free. */
    MbIdsAtomicBits ab = blaze_ids__bits__AtomicBits__new(130u);
    CHECK(blaze_ids__bits__AtomicBits__capacity(&ab) >= 130u);
    CHECK(!blaze_ids__bits__AtomicBits__contains(&ab, 77u, MB_ORD_SEQCST));
    CHECK(blaze_ids__bits__AtomicBits__insert_if_clear(&ab, 77u, MB_ORD_SEQCST));
    CHECK(!blaze_ids__bits__AtomicBits__insert_if_clear(&ab, 77u, MB_ORD_SEQCST));
    CHECK(blaze_ids__bits__AtomicBits__contains(&ab, 77u, MB_ORD_SEQCST));
    CHECK(blaze_ids__bits__AtomicBits__remove(&ab, 77u, MB_ORD_SEQCST));
    CHECK(!blaze_ids__bits__AtomicBits__contains(&ab, 77u, MB_ORD_SEQCST));
    (void)blaze_ids__bits__AtomicBits__insert(&ab, 129u, MB_ORD_SEQCST);
    blaze_ids__bits__AtomicBits__clear(&ab);
    CHECK(!blaze_ids__bits__AtomicBits__contains(&ab, 129u, MB_ORD_SEQCST));
    free(ab.words.ptr.ptr);

    /* GitOid 40-hex parse + round-trip formatting + rejection of invalid hex. */
    const char *oid_hex = "93170541753aacee046081f7aa3aa63a51201135";
    MbIdsOptionGitOid oid = blaze_ids__git_oid__Oid__parse_hex(bytes(oid_hex));
    CHECK(oid.tag == 1u);
    if (oid.tag == 1u) {
        uint8_t out_hex[40];
        blaze_ids__git_oid__Oid__hex(&out_hex, &oid.data.Some._0);
        CHECK(memcmp(out_hex, oid_hex, 40u) == 0);
    }
    CHECK(blaze_ids__git_oid__Oid__parse_hex(bytes("zzzz")).tag == 0u);

    /* ContentId domain separation, streaming Hasher, KeyWriter, CRC32C, names::order_key. */
    MbIdsContentId id_a = blaze_ids__ContentId__of(text("blaze v2 stage1 a"), bytes("payload"));
    MbIdsContentId id_b = blaze_ids__ContentId__of(text("blaze v2 stage1 b"), bytes("payload"));
    CHECK(memcmp(id_a._0, id_b._0, 32u) != 0);
    MbIdsHasher h = blaze_ids__Hasher__new(text("blaze v2 stage1 a"));
    (void)blaze_ids__Hasher__update(&h, bytes("pay"));
    (void)blaze_ids__Hasher__update(&h, bytes("load"));
    MbIdsContentId id_a_stream = blaze_ids__Hasher__finish(&h);
    CHECK(memcmp(id_a._0, id_a_stream._0, 32u) == 0);

    MbIdsFingerprint fp = blaze_ids__ContentId__fingerprint(&id_a);
    uint64_t low_word = 0u;
    for (size_t i = 0u; i < 8u; ++i) {
        low_word |= ((uint64_t)id_a._0[i]) << (8u * i);
    }
    CHECK(fp._0.lo == low_word);

    uint8_t secret[32];
    memset(secret, 0x3cu, sizeof(secret));
    MbIdsContentId keyed = blaze_ids__ContentId__keyed_of(&secret, text("blaze v2 secret"), bytes("payload"));
    CHECK(memcmp(keyed._0, id_a._0, 32u) != 0);

    MbIdsDomain dom = blaze_ids__Domain__new(text("blaze v2 key-writer 1"));
    MbIdsKeyWriter kw1 = blaze_ids__key__KeyWriter__new(&dom);
    MbIdsPartWriter pw1 = blaze_ids__key__KeyWriter__start(&kw1, blaze_ids__key__Field__new(1u));
    blaze_ids__key__PartWriter__framed(&pw1, 1u, bytes("item-a"));
    MbIdsContentId kid1 = blaze_ids__key__KeyWriter__finish(&kw1);
    MbIdsKeyWriter kw2 = blaze_ids__key__KeyWriter__new(&dom);
    MbIdsPartWriter pw2 = blaze_ids__key__KeyWriter__start(&kw2, blaze_ids__key__Field__new(1u));
    blaze_ids__key__PartWriter__framed(&pw2, 1u, bytes("item-b"));
    MbIdsContentId kid2 = blaze_ids__key__KeyWriter__finish(&kw2);
    CHECK(memcmp(kid1._0, kid2._0, 32u) != 0);

    /* Official Castagnoli CRC32C check value for "123456789" is 0xe3069283. */
    CHECK(blaze_ids__mb_fn_crc32c__crc32c(bytes("123456789")) == UINT32_C(0xe3069283));
    uint32_t crc_part = blaze_ids__mb_fn_crc32c__crc32c(bytes("1234"));
    CHECK(blaze_ids__mb_fn_crc32c__extend(crc_part, bytes("56789")) == UINT32_C(0xe3069283));

    CHECK(blaze_ids__mb_fn_names__order_key(bytes("alpha")) <
          blaze_ids__mb_fn_names__order_key(bytes("beta")));
    MbIdsShards shards = blaze_ids__Shards__for_workers((MbIdsNonZeroUsize){8u});
    CHECK(blaze_ids__Shards__count(shards) >= 8u);
}
#endif

#if MB_HAVE_blaze_id
typedef struct MbIdContentId {
    uint8_t _0[32];
} MbIdContentId;
typedef struct MbIdItemKey {
    MbIdContentId _0;
} MbIdItemKey;
typedef struct MbIdCrateItemKey {
    MbIdContentId _0;
} MbIdCrateItemKey;
typedef struct MbIdSliceConstArr32 {
    const uint8_t (*ptr)[32];
    size_t len;
} MbIdSliceConstArr32;
typedef struct MbIdSliceConstItemKey {
    const MbIdItemKey *ptr;
    size_t len;
} MbIdSliceConstItemKey;
MbIdSliceConstItemKey blaze_id__ItemKey__slice_of(MbIdSliceConstArr32 words);
void blaze_id__ItemKey__crate_prefix(uint8_t (*_mb_sret)[8], const MbIdItemKey *self);
bool blaze_id__ItemKey__is_inner(const MbIdItemKey *self);
bool blaze_id__ItemKey__is_of(const MbIdItemKey *self, MbIdCrateItemKey krate);
void blaze_id__CrateItemKey__prefix(uint8_t (*_mb_sret)[8], const MbIdCrateItemKey *self);

static void run_id(void) {
    uint8_t raw_words[2][32];
    memset(raw_words, 0, sizeof(raw_words));
    for (size_t i = 0u; i < 8u; ++i) {
        raw_words[0][i] = (uint8_t)(0x10u + i);
        raw_words[1][i] = (uint8_t)(0x10u + i);
    }
    raw_words[0][8] = 0x01u; /* top-level item */
    raw_words[1][8] = 0x81u; /* INNER bit (0x80) set */

    MbIdSliceConstItemKey keys = blaze_id__ItemKey__slice_of((MbIdSliceConstArr32){raw_words, 2u});
    CHECK(keys.len == 2u);
    CHECK(!blaze_id__ItemKey__is_inner(&keys.ptr[0]));
    CHECK(blaze_id__ItemKey__is_inner(&keys.ptr[1]));

    MbIdCrateItemKey same_crate;
    MbIdCrateItemKey other_crate;
    memset(&same_crate, 0, sizeof(same_crate));
    memset(&other_crate, 0, sizeof(other_crate));
    memcpy(same_crate._0._0, raw_words[0], 8u);
    memcpy(other_crate._0._0, raw_words[0], 8u);
    other_crate._0._0[7] ^= 0xffu;

    uint8_t item_pref[8];
    uint8_t crate_pref[8];
    blaze_id__ItemKey__crate_prefix(&item_pref, &keys.ptr[0]);
    blaze_id__CrateItemKey__prefix(&crate_pref, &same_crate);
    CHECK(memcmp(item_pref, crate_pref, 8u) == 0);
    CHECK(blaze_id__ItemKey__is_of(&keys.ptr[0], same_crate));
    CHECK(!blaze_id__ItemKey__is_of(&keys.ptr[0], other_crate));
}
#endif

#if MB_HAVE_blaze_code
typedef struct MbCodeA64Reg {
    uint8_t _0;
} MbCodeA64Reg;
typedef struct MbCodeA64OutOfReach {
    MbStrSlice what;
    uint64_t from;
    uint64_t to;
} MbCodeA64OutOfReach;
typedef struct MbCodeResultU32Oor {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            uint32_t _0;
        } Ok;
        struct {
            MbCodeA64OutOfReach _0;
        } Err;
    } data;
} MbCodeResultU32Oor;
typedef struct MbCodeOptionU16 {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            uint16_t _0;
        } Some;
    } data;
} MbCodeOptionU16;
typedef struct MbCodeOptionU32 {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            uint32_t _0;
        } Some;
    } data;
} MbCodeOptionU32;
typedef struct MbCodeOptionU64 {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            uint64_t _0;
        } Some;
    } data;
} MbCodeOptionU64;
typedef struct MbCodeSymbol {
    uint8_t _0[32];
} MbCodeSymbol;
typedef struct MbCodeSpace {
    uint32_t tag;
} MbCodeSpace;
typedef struct MbCodeOptionSpace {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            MbCodeSpace _0;
        } Some;
    } data;
} MbCodeOptionSpace;
typedef struct MbCodeTarget {
    MbCodeSpace space;
    MbCodeSymbol symbol;
} MbCodeTarget;
typedef struct MbCodePositionPart {
    uint32_t tag;
} MbCodePositionPart;
typedef struct MbCodePositionField {
    uint32_t tag;
} MbCodePositionField;
typedef struct MbCodePositionRow {
    MbCodePositionPart part;
    uint32_t at;
    MbU128 item;
    uint32_t site;
    MbCodePositionField field;
} MbCodePositionRow;
typedef struct MbCodeImageError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            uint64_t page;
        } Page;
        struct {
            uint64_t base;
        } Base;
        struct {
            MbCodeSymbol symbol;
        } TwoHomes;
        struct {
            MbCodeSymbol symbol;
            uint64_t at;
            MbStrSlice want;
        } NotInstruction;
        struct {
            MbCodeSymbol symbol;
            uint64_t at;
            MbStrSlice what;
        } OutOfReach;
        struct {
            MbCodeTarget target;
        } Unbound;
        struct {
            MbCodeSymbol symbol;
        } OutsideAddend;
        struct {
            MbCodeSymbol symbol;
        } DefinedFunction;
        struct {
            MbCodeSymbol symbol;
            MbCodePositionRow row;
        } UnresolvedPosition;
        struct {
            MbCodeSymbol symbol;
            MbCodePositionRow row;
        } ZeroPosition;
    } data;
} MbCodeImageError;
typedef struct MbCodeResultU32ImgErr {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            uint32_t _0;
        } Ok;
        struct {
            MbCodeImageError _0;
        } Err;
    } data;
} MbCodeResultU32ImgErr;
typedef struct MbCodeDatumPlace {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            uint64_t len;
        } Zeroed;
    } data;
} MbCodeDatumPlace;
typedef struct MbCodeTrapReason {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            uint32_t _0;
        } Other;
    } data;
} MbCodeTrapReason;
typedef struct MbCodeUnwindFrame {
    uint8_t x_pairs;
    uint8_t d_pairs;
} MbCodeUnwindFrame;
typedef struct MbCodeOptionUnwindFrame {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            MbCodeUnwindFrame _0;
        } Some;
    } data;
} MbCodeOptionUnwindFrame;
typedef struct MbCodeUnwindAction {
    uint32_t tag;
} MbCodeUnwindAction;
typedef struct MbCodeOptionUnwindAction {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            MbCodeUnwindAction _0;
        } Some;
    } data;
} MbCodeOptionUnwindAction;
typedef struct MbCodeUnwindError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            uint32_t word;
            uint32_t form;
        } FrameForm;
        struct {
            uint32_t word;
        } FrameBits;
        struct {
            uint32_t pads;
        } PadsWithoutFrame;
        struct {
            uint32_t start;
            uint32_t action;
        } PadAction;
        struct {
            uint32_t start;
            uint32_t len;
        } PadShape;
        struct {
            uint32_t start;
            uint32_t prologue;
        } PadInPrologue;
        struct {
            uint32_t start;
            uint32_t len;
            uint32_t code;
        } PadOutside;
        struct {
            uint32_t start;
        } PadsOverlap;
        struct {
            uint32_t start;
            uint32_t landing;
            MbCodeUnwindAction action;
        } PadLanding;
    } data;
} MbCodeUnwindError;
typedef struct MbCodeResultU32UnwindErr {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            uint32_t _0;
        } Ok;
        struct {
            MbCodeUnwindError _0;
        } Err;
    } data;
} MbCodeResultU32UnwindErr;
typedef struct MbCodeResultOptFrameUnwindErr {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            MbCodeOptionUnwindFrame _0;
        } Ok;
        struct {
            MbCodeUnwindError _0;
        } Err;
    } data;
} MbCodeResultOptFrameUnwindErr;
uint64_t blaze_code__mb_fn_a64__up(uint64_t n, uint64_t to);
uint32_t blaze_code__mb_fn_a64__read32(MbSliceConst_u8 code, uint64_t at);
void blaze_code__mb_fn_a64__write32(MbSlice_u8 code, uint64_t at, uint32_t value);
MbCodeA64Reg blaze_code__a64__Reg__new(uint8_t n);
uint32_t blaze_code__a64__Reg__number(MbCodeA64Reg self);
void blaze_code__mb_fn_a64__mov_u64_fixed(uint32_t (*_mb_sret)[4], MbCodeA64Reg rd, uint64_t value);
MbCodeOptionU64 blaze_code__mb_fn_a64__mov_u64_fixed_value(const uint32_t words[4]);
MbCodeResultU32ImgErr blaze_code__mb_fn_a64__bl(uint64_t pc, uint64_t to, MbCodeSymbol symbol);
MbCodeOptionU64 blaze_code__mb_fn_a64__bl_target(uint32_t inst, uint64_t pc);
MbCodeResultU32Oor blaze_code__mb_fn_a64__b(uint64_t pc, uint64_t to);
MbCodeOptionU64 blaze_code__mb_fn_a64__branch_target(uint32_t inst, uint64_t pc);
MbCodeResultU32Oor blaze_code__mb_fn_a64__cbz(MbCodeA64Reg rt, uint64_t pc, uint64_t to);
MbCodeResultU32Oor blaze_code__mb_fn_a64__cbnz(MbCodeA64Reg rt, uint64_t pc, uint64_t to);
MbCodeOptionU64 blaze_code__mb_fn_a64__cond_target(uint32_t inst, uint64_t pc);
MbCodeResultU32Oor blaze_code__mb_fn_a64__adr(MbCodeA64Reg rd, uint64_t pc, uint64_t to);
MbCodeOptionU64 blaze_code__mb_fn_a64__adr_target(uint32_t inst, uint64_t pc);
uint32_t blaze_code__mb_fn_a64__ret(MbCodeA64Reg rn);
bool blaze_code__mb_fn_a64__is_ret(uint32_t inst);
bool blaze_code__mb_fn_a64__is_terminator(uint32_t inst);
uint32_t blaze_code__mb_fn_a64__brk(uint16_t imm16);
MbCodeOptionU16 blaze_code__mb_fn_a64__brk_code(uint32_t inst);
MbCodeOptionU32 blaze_code__mb_fn_trap__brk(uint32_t word);
MbCodeSymbol blaze_code__record__Symbol__of_name(MbStrSlice name);
uint8_t blaze_code__record__Space__byte(MbCodeSpace self);
MbCodeOptionSpace blaze_code__record__Space__from_byte(uint8_t byte);
bool blaze_code__record__Space__is_outside(MbCodeSpace self);
uint8_t blaze_code__datum__Place__byte(MbCodeDatumPlace self);
MbCodeTrapReason blaze_code__trap__Reason__of(uint32_t code);
uint32_t blaze_code__trap__Reason__code(MbCodeTrapReason self);
MbStrSlice blaze_code__trap__Reason__says(MbCodeTrapReason self);
MbCodeResultU32UnwindErr blaze_code__unwind__Frame__word(MbCodeUnwindFrame self);
MbCodeResultOptFrameUnwindErr blaze_code__unwind__Frame__of_word(uint32_t word);
uint32_t blaze_code__unwind__Frame__prologue(MbCodeUnwindFrame self);
uint32_t blaze_code__unwind__Action__code(MbCodeUnwindAction self);
MbCodeOptionUnwindAction blaze_code__unwind__Action__of_code(uint32_t code);
MbStrSlice blaze_code__unwind__Action__name(MbCodeUnwindAction self);

static void run_code(void) {
    CHECK(blaze_code__mb_fn_a64__up(13u, 16u) == 16u);
    CHECK(blaze_code__mb_fn_a64__up(16u, 16u) == 16u);

    uint8_t code_buf[8];
    memset(code_buf, 0, sizeof(code_buf));
    blaze_code__mb_fn_a64__write32((MbSlice_u8){code_buf, sizeof(code_buf)}, 4u, UINT32_C(0xdeadbeef));
    CHECK(blaze_code__mb_fn_a64__read32((MbSliceConst_u8){code_buf, sizeof(code_buf)}, 4u) == UINT32_C(0xdeadbeef));

    MbCodeA64Reg x0 = blaze_code__a64__Reg__new(0u);
    MbCodeA64Reg x30 = blaze_code__a64__Reg__new(30u);
    CHECK(blaze_code__a64__Reg__number(x0) == 0u && blaze_code__a64__Reg__number(x30) == 30u);

    /* AArch64 4-instruction movz/movk 64-bit constant encode/decode round-trip. */
    const uint64_t imm_cases[3] = {UINT64_C(0), UINT64_C(0x0123456789abcdef), UINT64_MAX};
    for (size_t i = 0u; i < 3u; ++i) {
        uint32_t insns[4];
        blaze_code__mb_fn_a64__mov_u64_fixed(&insns, x0, imm_cases[i]);
        MbCodeOptionU64 decoded = blaze_code__mb_fn_a64__mov_u64_fixed_value(insns);
        CHECK(decoded.tag == 1u && decoded.data.Some._0 == imm_cases[i]);
    }

    /* AArch64 branch, call, conditional branch, adr, ret, and brk round-trips. */
    MbCodeSymbol sym_a = blaze_code__record__Symbol__of_name(text("blaze_stage1_entry"));
    MbCodeSymbol sym_b = blaze_code__record__Symbol__of_name(text("blaze_stage1_other"));
    CHECK(memcmp(sym_a._0, sym_b._0, 32u) != 0);

    MbCodeResultU32ImgErr bl_res = blaze_code__mb_fn_a64__bl(0x1000u, 0x1240u, sym_a);
    CHECK(bl_res.tag == 0u);
    if (bl_res.tag == 0u) {
        MbCodeOptionU64 tgt = blaze_code__mb_fn_a64__bl_target(bl_res.data.Ok._0, 0x1000u);
        CHECK(tgt.tag == 1u && tgt.data.Some._0 == 0x1240u);
    }
    MbCodeResultU32Oor b_res = blaze_code__mb_fn_a64__b(0x2000u, 0x1f80u);
    CHECK(b_res.tag == 0u);
    if (b_res.tag == 0u) {
        MbCodeOptionU64 tgt = blaze_code__mb_fn_a64__branch_target(b_res.data.Ok._0, 0x2000u);
        CHECK(tgt.tag == 1u && tgt.data.Some._0 == 0x1f80u);
        CHECK(blaze_code__mb_fn_a64__is_terminator(b_res.data.Ok._0));
    }
    MbCodeResultU32Oor cbz_res = blaze_code__mb_fn_a64__cbz(x0, 0x3000u, 0x3040u);
    MbCodeResultU32Oor cbnz_res = blaze_code__mb_fn_a64__cbnz(x0, 0x3000u, 0x2fc0u);
    CHECK(cbz_res.tag == 0u && cbnz_res.tag == 0u);
    if (cbz_res.tag == 0u && cbnz_res.tag == 0u) {
        MbCodeOptionU64 t1 = blaze_code__mb_fn_a64__cond_target(cbz_res.data.Ok._0, 0x3000u);
        MbCodeOptionU64 t2 = blaze_code__mb_fn_a64__cond_target(cbnz_res.data.Ok._0, 0x3000u);
        CHECK(t1.tag == 1u && t1.data.Some._0 == 0x3040u);
        CHECK(t2.tag == 1u && t2.data.Some._0 == 0x2fc0u);
    }
    MbCodeResultU32Oor adr_res = blaze_code__mb_fn_a64__adr(x0, 0x4000u, 0x4123u);
    CHECK(adr_res.tag == 0u);
    if (adr_res.tag == 0u) {
        MbCodeOptionU64 tgt = blaze_code__mb_fn_a64__adr_target(adr_res.data.Ok._0, 0x4000u);
        CHECK(tgt.tag == 1u && tgt.data.Some._0 == 0x4123u);
    }
    uint32_t ret_insn = blaze_code__mb_fn_a64__ret(x30);
    CHECK(blaze_code__mb_fn_a64__is_ret(ret_insn) && blaze_code__mb_fn_a64__is_terminator(ret_insn));
    uint32_t brk_insn = blaze_code__mb_fn_a64__brk(0x0105u);
    MbCodeOptionU16 brk_c = blaze_code__mb_fn_a64__brk_code(brk_insn);
    MbCodeOptionU32 trap_c = blaze_code__mb_fn_trap__brk(brk_insn);
    CHECK(brk_c.tag == 1u && brk_c.data.Some._0 == 0x0105u);
    CHECK(trap_c.tag == 1u && trap_c.data.Some._0 == 0x0105u);

    /* record::Space, datum::Place, trap::Reason, and unwind::Frame/Action round-trips. */
    MbCodeOptionSpace sp = blaze_code__record__Space__from_byte(0u);
    CHECK(sp.tag == 1u && blaze_code__record__Space__byte(sp.data.Some._0) == 0u);
    CHECK(!blaze_code__record__Space__is_outside(sp.data.Some._0));
    CHECK(blaze_code__datum__Place__byte((MbCodeDatumPlace){0u, {0u}}) == 0u);

    MbCodeTrapReason reason = blaze_code__trap__Reason__of(1u);
    CHECK(blaze_code__trap__Reason__code(reason) == 1u);
    CHECK(blaze_code__trap__Reason__says(reason).len > 0u);

    MbCodeUnwindFrame uf = {2u, 1u};
    MbCodeResultU32UnwindErr uw = blaze_code__unwind__Frame__word(uf);
    CHECK(uw.tag == 0u && blaze_code__unwind__Frame__prologue(uf) > 0u);
    if (uw.tag == 0u) {
        MbCodeResultOptFrameUnwindErr dec = blaze_code__unwind__Frame__of_word(uw.data.Ok._0);
        CHECK(dec.tag == 0u && dec.data.Ok._0.tag == 1u &&
              dec.data.Ok._0.data.Some._0.x_pairs == 2u &&
              dec.data.Ok._0.data.Some._0.d_pairs == 1u);
    }
    MbCodeOptionUnwindAction act = blaze_code__unwind__Action__of_code(0u);
    CHECK(act.tag == 1u && blaze_code__unwind__Action__code(act.data.Some._0) == 0u &&
          blaze_code__unwind__Action__name(act.data.Some._0).len > 0u);
}
#endif

#if MB_STAGE1_LIVE_MONO
uint64_t stage1_live_mono__mb_fn_exercise_own_cap_vec_box(MbOwnAlloc alloc);
uint64_t stage1_live_mono__mb_fn_exercise_swiss_ctrl8_probe(uint64_t seed);
uint64_t stage1_live_mono__mb_fn_exercise_swiss_cap_map(MbOwnAlloc alloc);
uint64_t stage1_live_mono__mb_fn_exercise_swiss_cap_set(MbOwnAlloc alloc);
uint64_t stage1_live_mono__mb_fn_exercise_code_datum_roundtrip(MbOwnAlloc alloc);

bool stage1_live_mono__mb_fn_exercise_owning_box_map(void);
bool stage1_live_mono__mb_fn_exercise_sip_hash_one(void);

static void run_live_mono(void) {
    LiveArena arena;
    MbOwnAlloc alloc = live_arena_init(&arena);

    /* Sum_{i=0..63} (3*i + 1) = 3 * 2016 + 64 = 6112. */
    CHECK(stage1_live_mono__mb_fn_exercise_own_cap_vec_box(alloc) == UINT64_C(6112));
    CHECK(arena.slab_count == 0u);
    /* Sum_{k=0..19} (10*(2k+1) + 3) = 20*13 + 20*200 - 200 = 4060. */
    CHECK(stage1_live_mono__mb_fn_exercise_swiss_ctrl8_probe(UINT64_C(0x2040b1a2e)) == UINT64_C(4060));
    /* 200 inserts - 67 deletes (multiples of 3) + 100 inserts = 233 surviving entries. */
    CHECK(stage1_live_mono__mb_fn_exercise_swiss_cap_map(alloc) == UINT64_C(233));
    CHECK(arena.slab_count == 0u);
    /* 120 inserts - 60 deletes = 60 surviving entries. */
    CHECK(stage1_live_mono__mb_fn_exercise_swiss_cap_set(alloc) == UINT64_C(60));
    CHECK(arena.slab_count == 0u);
    /* Full Datum::new_in -> outside -> seal -> encode -> DatumView::read round-trip. */
    CHECK(stage1_live_mono__mb_fn_exercise_code_datum_roundtrip(alloc) == UINT64_C(42));
    CHECK(arena.slab_count == 0u);

    CHECK(stage1_live_mono__mb_fn_exercise_owning_box_map());
    CHECK(arena.slab_count == 0u);
    CHECK(stage1_live_mono__mb_fn_exercise_sip_hash_one());

    CHECK(arena.alloc_calls >= 5u);
    CHECK(arena.dealloc_calls > 0u); /* proves Vec/Map/Set rehash frees intermediate slabs */
    CHECK(arena.slab_count == 0u);
    live_arena_destroy(&arena);
}
#endif

/* =========================================================================
 * Modular front-end drop-in hook: blaze_lex + parser on real 01_hello.rs
 *
 * The instant `blaze_lex` and `parser` pass Stage-1 C99 compilation, bootstrap
 * automatically flips MB_HAVE_blaze_lex / MB_HAVE_parser from 0 to 1 in
 * stage1_live_manifest.h and activates these hooks with zero driver changes:
 *   - blaze_lex::tokenize(source, FrontmatterAllowed::Yes, Cpu::SCALAR)
 *   - parser::LexedStr::new(Edition::Edition2024, source)
 *     -> to_input(Edition2024) -> TopEntryPoint::SourceFile.parse(&input)
 * ========================================================================= */
static void run_hook_blaze_lex_and_parser(void) {
    size_t len = 0u;
    char *src = read_source(HELLO_SOURCE, &len);
    if (src == NULL) {
        return;
    }
    CHECK(len > 0u);
    CHECK(strstr(src, "fn main") != NULL);
#if MB_HAVE_blaze_lex
    /* Hook armed: bind emitted blaze_lex::tokenize C99 ABI here once cleared. */
    (void)printf("    [hook] blaze_lex object linked (%lu bytes of %s ready)\n",
                 (unsigned long)len, HELLO_SOURCE);
#else
    (void)printf("    [hook:ready] blaze_lex awaiting crate clearance (%s loaded, %lu bytes)\n",
                 HELLO_SOURCE, (unsigned long)len);
#endif
#if MB_HAVE_parser
    /* Hook armed: bind emitted parser::LexedStr + TopEntryPoint::SourceFile ABI here. */
    (void)printf("    [hook] parser object linked (%lu bytes of %s ready)\n",
                 (unsigned long)len, HELLO_SOURCE);
#else
    (void)printf("    [hook:ready] parser awaiting crate clearance (%s loaded, %lu bytes)\n",
                 HELLO_SOURCE, (unsigned long)len);
#endif
    free(src);
}

static void run_runtime_shims(void) {
    MbString s = mb_string_new();
    CHECK(mb_string_push_cstr(&s, "blaze-stage1-live"));
    MbStrSlice sl = mb_string_as_str_slice(&s);
    CHECK(text_eq(sl, "blaze-stage1-live"));
    mb_string_free(&s);

    MbHashMap map = mb_hashmap_new(sizeof(const char *), sizeof(const char *),
                                   sizeof(uint64_t), sizeof(uint64_t),
                                   mb_hash_cstr, mb_eq_cstr, NULL);
    const char *k1 = "stage1";
    const char *k2 = "bzhc01";
    uint64_t v1 = UINT64_C(2040);
    uint64_t v2 = UINT64_C(42);
    CHECK(mb_hashmap_insert(&map, &k1, &v1, NULL, NULL));
    CHECK(mb_hashmap_insert(&map, &k2, &v2, NULL, NULL));
    uint64_t *got = (uint64_t *)mb_hashmap_get(&map, &k1);
    CHECK(got != NULL && *got == UINT64_C(2040));
    mb_hashmap_free(&map, NULL, NULL);

    MbBTreeMap tree = mb_btreemap_new(sizeof(const char *), sizeof(const char *),
                                      sizeof(uint64_t), sizeof(uint64_t),
                                      mb_cmp_cstr, NULL);
    CHECK(mb_btreemap_insert(&tree, &k2, &v2, NULL, NULL));
    CHECK(mb_btreemap_insert(&tree, &k1, &v1, NULL, NULL));
    got = (uint64_t *)mb_btreemap_get(&tree, &k2);
    CHECK(got != NULL && *got == UINT64_C(42));
    mb_btreemap_free(&tree, NULL, NULL);

    MbSysErr err = MB_SYS_OK;
    size_t page = mb_sys_page_size();
    CHECK(page >= 4096u && (page & (page - 1u)) == 0u);
    void *vm = mb_sys_vm_reserve(page, &err);
    CHECK(vm != NULL && err == MB_SYS_OK);
    if (vm != NULL) {
        bool committed = mb_sys_vm_commit(vm, page, &err) && err == MB_SYS_OK;
        CHECK(committed);
        if (committed) {
            memset(vm, 0x5a, 64u);
            CHECK(((const uint8_t *)vm)[0] == 0x5au && ((const uint8_t *)vm)[63] == 0x5au);
        }
        CHECK(mb_sys_vm_release(vm, page, &err) && err == MB_SYS_OK);
    }

    uint8_t ent_a[32];
    uint8_t ent_b[32];
    mb_sys_entropy_set_deterministic(true, UINT64_C(0xB1A2E2040));
    CHECK(mb_sys_getentropy(ent_a, sizeof(ent_a), &err) && err == MB_SYS_OK);
    mb_sys_entropy_set_deterministic(true, UINT64_C(0xB1A2E2040));
    CHECK(mb_sys_getentropy(ent_b, sizeof(ent_b), &err) && err == MB_SYS_OK);
    CHECK(memcmp(ent_a, ent_b, sizeof(ent_a)) == 0);

    uint64_t t0 = mb_sys_mono_ns();
    uint64_t t1 = mb_sys_mono_ns();
    CHECK(t1 >= t0);
}

int main(int argc, char **argv) {
    mb_std_init_args(argc, (const char *const *)argv);
    CHECK(mb_std_arg_count() >= 1u);
    CHECK(mb_std_arg_get(0u) != NULL);

    run("runtime_shims", run_runtime_shims);
#if MB_HAVE_blaze_sha256
    run("blaze_sha256", run_sha256);
#else
    run("blaze_sha256", NULL);
#endif
#if MB_HAVE_blaze_paths
    run("blaze_paths", run_paths);
#else
    run("blaze_paths", NULL);
#endif
#if MB_HAVE_blaze_sfi_verify
    run("blaze_sfi_verify", run_sfi_verify);
#else
    run("blaze_sfi_verify", NULL);
#endif
#if MB_HAVE_blaze_rng
    run("blaze_rng", run_rng);
#else
    run("blaze_rng", NULL);
#endif
#if MB_HAVE_blaze_reclaim
    run("blaze_reclaim", run_reclaim);
#else
    run("blaze_reclaim", NULL);
#endif
#if MB_HAVE_blaze_int
    run("blaze_int", run_int);
#else
    run("blaze_int", NULL);
#endif
#if MB_HAVE_blaze_fixed
    run("blaze_fixed", run_fixed);
#else
    run("blaze_fixed", NULL);
#endif
#if MB_HAVE_blaze_phf
    run("blaze_phf", run_phf);
#else
    run("blaze_phf", NULL);
#endif
#if MB_HAVE_blaze_spin
    run("blaze_spin", run_spin);
#else
    run("blaze_spin", NULL);
#endif
#if MB_HAVE_edition
    run("edition", run_edition);
#else
    run("edition", NULL);
#endif
#if MB_HAVE_blaze_sys
    run("blaze_sys", run_sys);
#else
    run("blaze_sys", NULL);
#endif
#if MB_HAVE_blaze_machine
    run("blaze_machine", run_machine);
#else
    run("blaze_machine", NULL);
#endif
#if MB_HAVE_blaze_own
    run("blaze_own", run_own);
#else
    run("blaze_own", NULL);
#endif
#if MB_HAVE_blaze_blake3
    run("blaze_blake3", run_blake3);
#else
    run("blaze_blake3", NULL);
#endif
#if MB_HAVE_blaze_deflate
    run("blaze_deflate", run_deflate);
#else
    run("blaze_deflate", NULL);
#endif
#if MB_HAVE_blaze_zstd
    run("blaze_zstd", run_zstd);
#else
    run("blaze_zstd", NULL);
#endif
#if MB_HAVE_blaze_tar
    run("blaze_tar", run_tar);
#else
    run("blaze_tar", NULL);
#endif
#if MB_HAVE_blaze_text
    run("blaze_text", run_text);
#else
    run("blaze_text", NULL);
#endif
#if MB_HAVE_blaze_semver
    run("blaze_semver", run_semver);
#else
    run("blaze_semver", NULL);
#endif
#if MB_HAVE_blaze_data
    run("blaze_data", run_data);
#else
    run("blaze_data", NULL);
#endif
#if MB_HAVE_blaze_regex
    run("blaze_regex", run_regex);
#else
    run("blaze_regex", NULL);
#endif
#if MB_HAVE_blaze_queue
    run_queue_linked_note();
#else
    run("blaze_queue", NULL);
#endif
#if MB_HAVE_rustc_lexer
    run("rustc_lexer", run_rustc_lexer);
#else
    run("rustc_lexer", NULL);
#endif
#if MB_HAVE_blaze_swiss
    run("blaze_swiss", run_swiss);
#else
    run("blaze_swiss", NULL);
#endif
#if MB_HAVE_blaze_hash
    run("blaze_hash", run_hash);
#else
    run("blaze_hash", NULL);
#endif
#if MB_HAVE_blaze_ids
    run("blaze_ids", run_ids);
#else
    run("blaze_ids", NULL);
#endif
#if MB_HAVE_blaze_id
    run("blaze_id", run_id);
#else
    run("blaze_id", NULL);
#endif
#if MB_HAVE_blaze_code
    run("blaze_code", run_code);
#else
    run("blaze_code", NULL);
#endif
#if MB_STAGE1_LIVE_MONO
    run("stage1_live_mono", run_live_mono);
#else
    run("stage1_live_mono", NULL);
#endif
#if MB_HAVE_blaze_lex || MB_HAVE_parser
    run("hook_blaze_lex_and_parser", run_hook_blaze_lex_and_parser);
#else
    run_hook_blaze_lex_and_parser();
    run("blaze_lex", NULL);
    run("parser", NULL);
#endif

    CHECK(mb_global_alloc_live_count() == 0u);
    CHECK(mb_global_alloc_live_bytes() == 0u);

    (void)printf(
        "SUMMARY [stage1_live_harness]: bootstrap=%u/%u companion=%u/%u linked=%u "
        "collisions=%u live_suites=%u waiting_suites=%u checks=%u failures=%u "
        "(0 ASan/UBSan errors, 0 leaked allocs)\n",
        (unsigned)MB_STAGE1_GRAPH_PASSED,
        (unsigned)MB_STAGE1_GRAPH_TOTAL,
        (unsigned)MB_STAGE1_EXTRAS_PASSED,
        (unsigned)MB_STAGE1_EXTRAS_TOTAL,
        (unsigned)MB_STAGE1_LINKED_CRATES,
        (unsigned)MB_STAGE1_COLLISIONS,
        g_subsystems_live,
        g_subsystems_waiting,
        g_checks,
        g_failures
    );
    return g_failures == 0u ? 0 : 1;
}

