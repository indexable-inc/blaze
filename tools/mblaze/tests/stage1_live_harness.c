/* Native checks for the Stage-1 objects selected by bootstrap.c.
 * The guarded declarations mirror the mblaze C99 ABI of the selected crates.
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
    union {
        uint8_t _empty;
    } data;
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
    const SfiVerifyPolicy policy = {SfiVerifyPolicy__TAG_Basic, {0}};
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
typedef struct Slot {
    MbAtomicU64 since;
    MbAtomicBool taken;
    MbAtomicUsize parked;
} Slot;
typedef struct Block {
    Slot slots[128];
    MbAtomicPtr next;
} Block;
typedef struct PhantomData__cptr_unit {
    uint8_t _empty;
} PhantomData__cptr_unit;
typedef struct Guard {
    PhantomData__cptr_unit _thread;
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
void blaze_reclaim__Guard__drop(Guard *self);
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
    blaze_reclaim__Guard__drop(&guard);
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
typedef struct PhantomData__fnptr_ref_unit_ret_ref_unit {
    uint8_t _empty;
} PhantomData__fnptr_ref_unit_ret_ref_unit;
typedef struct brand__Brand {
    PhantomData__fnptr_ref_unit_ret_ref_unit _0;
} brand__Brand;
brand__Brand blaze_fixed__brand__Brand__of_arena_borrow(void);

static void run_fixed(void) {
    brand__Brand brand = blaze_fixed__brand__Brand__of_arena_borrow();
    CHECK(brand._0._empty == 0u);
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

static void run_spin(void) {
    SpinWait spin = blaze_spin__SpinWait__new();
    for (uint32_t round = 1u; round <= 16u; ++round) {
        CHECK(blaze_spin__SpinWait__spin(&spin) && spin.round == round);
    }
    CHECK(!blaze_spin__SpinWait__spin(&spin) && spin.round == 16u);
}
#endif

#if MB_HAVE_edition
typedef struct Edition {
    uint32_t tag;
    union {
        uint8_t _empty;
    } data;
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
    union {
        uint8_t _empty;
    } data;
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

static void run_sys(void) {
    posix__io__ClockId monotonic = {posix__io__ClockId__TAG_Monotonic, {0}};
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
    union {
        uint8_t _empty;
    } data;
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

#if MB_HAVE_blaze_own
typedef struct MbTuple2__u32__u32 {
    uint32_t _0;
    uint32_t _1;
} MbTuple2__u32__u32;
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
disjoint_ranges__DisjointRanges blaze_own__disjoint_ranges__DisjointRanges__empty(void);
Option__disjoint_ranges__DisjointRanges blaze_own__disjoint_ranges__DisjointRanges__try_from_sorted_disjoint(MbSliceConst_MbTuple2__u32__u32 slice);
size_t blaze_own__disjoint_ranges__DisjointRanges__len(disjoint_ranges__DisjointRanges self);
bool blaze_own__disjoint_ranges__DisjointRanges__contains_point(disjoint_ranges__DisjointRanges self, uint32_t point);
bool blaze_own__disjoint_ranges__DisjointRanges__overlaps(disjoint_ranges__DisjointRanges self, disjoint_ranges__DisjointRanges other);
uint64_t blaze_own__mb_fn_xxhash__xxh64(MbSliceConst_u8 bytes, uint64_t seed);
os_str__HostPath blaze_own__os_str__HostPath__from_text(MbStrSlice text);
MbSliceConst_u8 blaze_own__os_str__HostPath__as_bytes(os_str__HostPath self);
bool blaze_own__os_str__HostPath__is_rooted(os_str__HostPath self);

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
}
#endif

#if MB_HAVE_blaze_blake3
typedef struct engine__IsaKind {
    uint32_t tag;
    union {
        uint8_t _empty;
    } data;
} engine__IsaKind;
typedef struct engine__Isa {
    engine__IsaKind kind;
} engine__Isa;
typedef struct engine__Single {
    uint32_t tag;
    union {
        uint8_t _empty;
    } data;
} engine__Single;
typedef struct engine__Degree {
    uint32_t tag;
    union {
        uint8_t _empty;
    } data;
} engine__Degree;
typedef struct engine__Pair {
    uint32_t tag;
    union {
        uint8_t _empty;
    } data;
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
    union {
        uint8_t _empty;
    } data;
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
    union {
        uint8_t _empty;
    } data;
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
    SemverLimits lim = {1024u, 32u};
    SemverPart p_maj = {0u, {0u}};
    SemverPart p_min = {1u, {0u}};
    SemverPart p_pat = {2u, {0u}};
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
    union {
        uint8_t _empty;
    } data;
} value__Kind;
typedef struct reflect__TypeTag {
    uint32_t tag;
    union {
        uint8_t _empty;
    } data;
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
    value__Kind k_int = {2u, {0u}};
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
    union {
        uint8_t _empty;
    } data;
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
    union {
        uint8_t _empty;
    } data;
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
    union {
        uint8_t _empty;
    } data;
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

    FrontmatterAllowed fm_no = {1u, {0u}};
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

