#include "abi_layout.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* =========================================================================
 * Minimal Strict ISO C99 Test Harness
 * ========================================================================= */

static int g_checks_run = 0;
static int g_checks_failed = 0;

#define CHECK(cond, msg)                                                       \
    do {                                                                       \
        g_checks_run += 1;                                                     \
        if (!(cond)) {                                                         \
            g_checks_failed += 1;                                              \
            (void)fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__,    \
                          (msg));                                              \
        }                                                                      \
    } while (0)

#define CHECK_EQ_U64(actual, expected, msg)                                    \
    do {                                                                       \
        uint64_t mb_act_ = (uint64_t)(actual);                                 \
        uint64_t mb_exp_ = (uint64_t)(expected);                               \
        g_checks_run += 1;                                                     \
        if (mb_act_ != mb_exp_) {                                              \
            g_checks_failed += 1;                                              \
            (void)fprintf(stderr,                                              \
                          "FAIL [%s:%d]: %s (got %llu, expected %llu)\n",      \
                          __FILE__, __LINE__, (msg),                           \
                          (unsigned long long)mb_act_,                         \
                          (unsigned long long)mb_exp_);                        \
        }                                                                      \
    } while (0)

/* =========================================================================
 * Live C99 Reference Types for Direct sizeof / offsetof Cross-Verification
 * ========================================================================= */

typedef struct RefCStruct {
    uint8_t  a;
    uint64_t b;
    uint16_t c;
    uint8_t  d;
} RefCStruct;

/* Physical field order emitted for #[repr(Rust)] { a: u8, b: u64, c: u16, d: u8 } */
typedef struct RefRustReordered {
    uint64_t b;
    uint16_t c;
    uint8_t  a;
    uint8_t  d;
} RefRustReordered;

typedef struct RefInner {
    uint16_t tag;
    uint32_t value;
    uint8_t  flags;
} RefInner;

typedef struct RefMid {
    uint8_t  lead;
    RefInner inner;
    uint64_t tail;
} RefMid;

typedef struct RefOuter {
    uint32_t id;
    RefMid   mid;
    RefInner items[3];
} RefOuter;

typedef union RefUnion {
    uint8_t  bytes[10];
    uint32_t word;
    uint64_t wide;
} RefUnion;

typedef struct RefCEnumVarA {
    uint8_t  x;
    uint32_t y;
} RefCEnumVarA;

typedef struct RefCEnumVarB {
    uint64_t p;
    uint8_t  q;
} RefCEnumVarB;

typedef struct RefCEnumTagged {
    int32_t tag;
    union {
        RefCEnumVarA a;
        RefCEnumVarB b;
    } payload;
} RefCEnumTagged;

/* Compile-time ISO C99 typedef assertions verifying exact same syntax emitted
 * by mb_layout_emit_c99_asserts(). */
typedef char mb_assert_size_RefCStruct[(sizeof(RefCStruct) == 24) ? 1 : -1];
typedef char mb_assert_offset_RefCStruct_a[(offsetof(RefCStruct, a) == 0) ? 1 : -1];
typedef char mb_assert_offset_RefCStruct_b[(offsetof(RefCStruct, b) == 8) ? 1 : -1];
typedef char mb_assert_offset_RefCStruct_c[(offsetof(RefCStruct, c) == 16) ? 1 : -1];
typedef char mb_assert_offset_RefCStruct_d[(offsetof(RefCStruct, d) == 18) ? 1 : -1];

typedef char mb_assert_size_RefRustReordered[(sizeof(RefRustReordered) == 16) ? 1 : -1];
typedef char mb_assert_offset_RefRustReordered_b[(offsetof(RefRustReordered, b) == 0) ? 1 : -1];
typedef char mb_assert_offset_RefRustReordered_c[(offsetof(RefRustReordered, c) == 8) ? 1 : -1];
typedef char mb_assert_offset_RefRustReordered_a[(offsetof(RefRustReordered, a) == 10) ? 1 : -1];
typedef char mb_assert_offset_RefRustReordered_d[(offsetof(RefRustReordered, d) == 11) ? 1 : -1];

/* =========================================================================
 * 1. Primitives, Pointers, Fat Pointers, and ZSTs (64-bit & 32-bit/wasm32)
 * ========================================================================= */

static void test_primitives_and_pointers(void) {
    MbAbiCtx ctx64;
    MbAbiCtx ctx32;
    const MbAbiLayout *lay = NULL;
    MbAbiTypeId ty;

    CHECK(mb_abi_ctx_init(&ctx64, mb_abi_target_aarch64_darwin()), "init 64-bit ctx");
    CHECK(mb_abi_ctx_init(&ctx32, mb_abi_target_wasm32()), "init wasm32 ctx");

    /* Unit () and Never ! */
    ty = mb_abi_add_prim(&ctx64, MB_ABI_PRIM_UNIT);
    CHECK(mb_layout_compute(&ctx64, ty, &lay) == MB_LAY_OK, "unit layout");
    CHECK_EQ_U64(lay->size, 0, "unit size");
    CHECK_EQ_U64(lay->align, 1, "unit align");
    CHECK(lay->is_zst && !lay->is_uninhabited && !lay->niche.present, "unit flags");

    ty = mb_abi_add_prim(&ctx64, MB_ABI_PRIM_NEVER);
    CHECK(mb_layout_compute(&ctx64, ty, &lay) == MB_LAY_OK, "never layout");
    CHECK_EQ_U64(lay->size, 0, "never size");
    CHECK_EQ_U64(lay->align, 1, "never align");
    CHECK(lay->is_zst && lay->is_uninhabited, "never flags");

    /* bool and char */
    ty = mb_abi_add_prim(&ctx64, MB_ABI_PRIM_BOOL);
    CHECK(mb_layout_compute(&ctx64, ty, &lay) == MB_LAY_OK, "bool layout");
    CHECK_EQ_U64(lay->size, 1, "bool size");
    CHECK_EQ_U64(lay->align, 1, "bool align");
    CHECK(lay->niche.present, "bool has niche");
    CHECK_EQ_U64(lay->niche.valid_start, 0, "bool valid_start");
    CHECK_EQ_U64(lay->niche.valid_end, 1, "bool valid_end");
    CHECK_EQ_U64(lay->niche.niche_count, 254, "bool niche_count");

    ty = mb_abi_add_prim(&ctx64, MB_ABI_PRIM_CHAR);
    CHECK(mb_layout_compute(&ctx64, ty, &lay) == MB_LAY_OK, "char layout");
    CHECK_EQ_U64(lay->size, 4, "char size");
    CHECK_EQ_U64(lay->align, 4, "char align");
    CHECK(lay->niche.present, "char has niche");
    CHECK_EQ_U64(lay->niche.valid_end, UINT64_C(0x10FFFF), "char valid_end");

    /* All integer & float widths */
    {
        static const struct {
            MbAbiPrim prim;
            uint64_t  sz64;
            uint64_t  al64;
            uint64_t  sz32;
            uint64_t  al32;
        } cases[] = {
            { MB_ABI_PRIM_I8,    1u,  1u,  1u,  1u },
            { MB_ABI_PRIM_U8,    1u,  1u,  1u,  1u },
            { MB_ABI_PRIM_I16,   2u,  2u,  2u,  2u },
            { MB_ABI_PRIM_U16,   2u,  2u,  2u,  2u },
            { MB_ABI_PRIM_I32,   4u,  4u,  4u,  4u },
            { MB_ABI_PRIM_U32,   4u,  4u,  4u,  4u },
            { MB_ABI_PRIM_I64,   8u,  8u,  8u,  8u },
            { MB_ABI_PRIM_U64,   8u,  8u,  8u,  8u },
            { MB_ABI_PRIM_I128, 16u,  8u, 16u,  8u },
            { MB_ABI_PRIM_U128, 16u,  8u, 16u,  8u },
            { MB_ABI_PRIM_ISIZE, 8u,  8u,  4u,  4u },
            { MB_ABI_PRIM_USIZE, 8u,  8u,  4u,  4u },
            { MB_ABI_PRIM_F32,   4u,  4u,  4u,  4u },
            { MB_ABI_PRIM_F64,   8u,  8u,  8u,  8u }
        };
        size_t i;
        for (i = 0u; i < sizeof(cases) / sizeof(cases[0]); ++i) {
            MbAbiTypeId t64 = mb_abi_add_prim(&ctx64, cases[i].prim);
            MbAbiTypeId t32 = mb_abi_add_prim(&ctx32, cases[i].prim);
            CHECK(mb_layout_compute(&ctx64, t64, &lay) == MB_LAY_OK, "prim64");
            CHECK_EQ_U64(lay->size, cases[i].sz64, "prim64 size");
            CHECK_EQ_U64(lay->align, cases[i].al64, "prim64 align");
            CHECK(!lay->niche.present, "plain int/float has no niche");

            CHECK(mb_layout_compute(&ctx32, t32, &lay) == MB_LAY_OK, "prim32");
            CHECK_EQ_U64(lay->size, cases[i].sz32, "prim32 size");
            CHECK_EQ_U64(lay->align, cases[i].al32, "prim32 align");
        }
    }

    /* Raw pointers, references, fat pointers (&[T], &str, &dyn Trait), fn ptrs */
    ty = mb_abi_add_raw_ptr(&ctx64, false);
    CHECK(mb_layout_compute(&ctx64, ty, &lay) == MB_LAY_OK, "thin raw ptr 64");
    CHECK_EQ_U64(lay->size, 8, "thin raw ptr 64 size");
    CHECK_EQ_U64(lay->align, 8, "thin raw ptr 64 align");
    CHECK(!lay->niche.present, "raw ptr has no niche");

    ty = mb_abi_add_raw_ptr(&ctx64, true);
    CHECK(mb_layout_compute(&ctx64, ty, &lay) == MB_LAY_OK, "fat raw ptr 64");
    CHECK_EQ_U64(lay->size, 16, "fat raw ptr 64 size");
    CHECK_EQ_U64(lay->align, 8, "fat raw ptr 64 align");
    CHECK(!lay->niche.present, "fat raw ptr has no niche");

    ty = mb_abi_add_ref(&ctx64, true); /* &[T], &str, &dyn Trait */
    CHECK(mb_layout_compute(&ctx64, ty, &lay) == MB_LAY_OK, "fat ref 64");
    CHECK_EQ_U64(lay->size, 16, "fat ref 64 size");
    CHECK_EQ_U64(lay->align, 8, "fat ref 64 align");
    CHECK(lay->niche.present && lay->niche.offset == 0 && lay->niche.niche_count == 1,
          "fat ref has non-null niche at offset 0");

    ty = mb_abi_add_ref(&ctx32, true);
    CHECK(mb_layout_compute(&ctx32, ty, &lay) == MB_LAY_OK, "fat ref wasm32");
    CHECK_EQ_U64(lay->size, 8, "fat ref wasm32 size");
    CHECK_EQ_U64(lay->align, 4, "fat ref wasm32 align");
    CHECK(lay->niche.present && lay->niche.scalar_size == 4, "fat ref wasm32 niche");

    ty = mb_abi_add_fn_ptr(&ctx64);
    CHECK(mb_layout_compute(&ctx64, ty, &lay) == MB_LAY_OK, "fn ptr 64");
    CHECK_EQ_U64(lay->size, 8, "fn ptr 64 size");
    CHECK_EQ_U64(lay->align, 8, "fn ptr 64 align");
    CHECK(lay->niche.present && lay->niche.niche_count == 1, "fn ptr niche");

    /* ZST arrays [u8; 0], [(); 0], and aligned ZST [u64; 0] */
    {
        MbAbiTypeId u8_ty = mb_abi_add_prim(&ctx64, MB_ABI_PRIM_U8);
        MbAbiTypeId u64_ty = mb_abi_add_prim(&ctx64, MB_ABI_PRIM_U64);
        MbAbiTypeId z_u8 = mb_abi_add_array(&ctx64, u8_ty, UINT64_C(0));
        MbAbiTypeId z_u64 = mb_abi_add_array(&ctx64, u64_ty, UINT64_C(0));

        CHECK(mb_layout_compute(&ctx64, z_u8, &lay) == MB_LAY_OK, "[u8; 0]");
        CHECK_EQ_U64(lay->size, 0, "[u8; 0] size");
        CHECK_EQ_U64(lay->align, 1, "[u8; 0] align");
        CHECK(lay->is_zst && !lay->niche.present, "[u8; 0] flags");

        CHECK(mb_layout_compute(&ctx64, z_u64, &lay) == MB_LAY_OK, "[u64; 0]");
        CHECK_EQ_U64(lay->size, 0, "[u64; 0] size");
        CHECK_EQ_U64(lay->align, 8, "[u64; 0] preserves elem align");
        CHECK(lay->is_zst, "[u64; 0] is zst");
    }

    mb_abi_ctx_destroy(&ctx64);
    mb_abi_ctx_destroy(&ctx32);
}

/* =========================================================================
 * 2. Structs: #[repr(C)], #[repr(Rust)], #[repr(transparent)],
 *    #[repr(align(128))], #[repr(packed(N))], Unions, and Live C99 Comparison
 * ========================================================================= */

static void test_structs_unions_and_live_c99(void) {
    MbAbiCtx ctx;
    MbAbiTypeId u8_ty, u16_ty, u32_ty, u64_ty, unit_ty, nz32_ty, phantom_ty;
    const MbAbiLayout *lay = NULL;

    CHECK(mb_abi_ctx_init(&ctx, mb_abi_target_host()), "init host ctx");
    u8_ty = mb_abi_add_prim(&ctx, MB_ABI_PRIM_U8);
    u16_ty = mb_abi_add_prim(&ctx, MB_ABI_PRIM_U16);
    u32_ty = mb_abi_add_prim(&ctx, MB_ABI_PRIM_U32);
    u64_ty = mb_abi_add_prim(&ctx, MB_ABI_PRIM_U64);
    unit_ty = mb_abi_add_prim(&ctx, MB_ABI_PRIM_UNIT);
    nz32_ty = mb_abi_add_prim(&ctx, MB_ABI_PRIM_NONZERO_U32);
    phantom_ty = mb_abi_add_phantom(&ctx);

    /* Match the signed and unsigned records in 60_abi_layout_contract.rs. */
    for (size_t i = 0; i < 2u; ++i) {
        MbAbiTypeId wide = mb_abi_add_prim(&ctx, i == 0u ? MB_ABI_PRIM_U128 : MB_ABI_PRIM_I128);
        MbAbiFieldDef fields[] = { { "tag", u8_ty }, { "val", wide } };
        MbAbiTypeId record = mb_abi_add_struct(&ctx, i == 0u ? "Unsigned" : "Signed",
                                               mb_repr_c(), fields, 2u);
        MbLayErr err = mb_layout_compute(&ctx, record, &lay);
        CHECK(err == MB_LAY_OK, "repr(C) wide integer record");
        if (err != MB_LAY_OK) { continue; }
        CHECK_EQ_U64(lay->size, 24, "wide record size");
        CHECK_EQ_U64(lay->align, 8, "wide record alignment");
        CHECK_EQ_U64(lay->field_offsets[1], 8, "wide payload offset");
    }

    /* #[repr(C)] vs live C99 RefCStruct */
    {
        MbAbiFieldDef fields[4] = {
            { "a", u8_ty },
            { "b", u64_ty },
            { "c", u16_ty },
            { "d", u8_ty }
        };
        MbAbiTypeId c_st = mb_abi_add_struct(&ctx, "RefCStruct", mb_repr_c(), fields, 4u);
        MbAbiTypeId r_st = mb_abi_add_struct(&ctx, "RefRustReordered", mb_repr_rust(), fields, 4u);

        CHECK(mb_layout_compute(&ctx, c_st, &lay) == MB_LAY_OK, "repr(C) struct");
        CHECK_EQ_U64(lay->size, sizeof(RefCStruct), "repr(C) matches C99 sizeof");
        CHECK_EQ_U64(lay->align, 8, "repr(C) align");
        CHECK_EQ_U64(lay->field_offsets[0], offsetof(RefCStruct, a), "C offset a");
        CHECK_EQ_U64(lay->field_offsets[1], offsetof(RefCStruct, b), "C offset b");
        CHECK_EQ_U64(lay->field_offsets[2], offsetof(RefCStruct, c), "C offset c");
        CHECK_EQ_U64(lay->field_offsets[3], offsetof(RefCStruct, d), "C offset d");

        CHECK(mb_layout_compute(&ctx, r_st, &lay) == MB_LAY_OK, "repr(Rust) struct");
        CHECK_EQ_U64(lay->size, sizeof(RefRustReordered), "repr(Rust) matches reordered C99 sizeof");
        CHECK_EQ_U64(lay->align, 8, "repr(Rust) align");
        CHECK_EQ_U64(lay->field_offsets[0], offsetof(RefRustReordered, a), "Rust offset a");
        CHECK_EQ_U64(lay->field_offsets[1], offsetof(RefRustReordered, b), "Rust offset b");
        CHECK_EQ_U64(lay->field_offsets[2], offsetof(RefRustReordered, c), "Rust offset c");
        CHECK_EQ_U64(lay->field_offsets[3], offsetof(RefRustReordered, d), "Rust offset d");
        CHECK_EQ_U64(lay->field_order[0], 1, "physical field 0 is b (u64)");
        CHECK_EQ_U64(lay->field_order[1], 2, "physical field 1 is c (u16)");
        CHECK_EQ_U64(lay->field_order[2], 0, "physical field 2 is a (u8)");
        CHECK_EQ_U64(lay->field_order[3], 3, "physical field 3 is d (u8)");
    }

    /* #[repr(transparent)] valid & invalid cases */
    {
        MbAbiFieldDef good_fields[3] = {
            { "_p", phantom_ty },
            { "inner", nz32_ty },
            { "_u", unit_ty }
        };
        MbAbiFieldDef bad_two_data[2] = {
            { "x", u32_ty },
            { "y", u8_ty }
        };
        MbAbiTypeId z_u64 = mb_abi_add_array(&ctx, u64_ty, UINT64_C(0));
        MbAbiFieldDef bad_aligned_zst[2] = {
            { "x", u32_ty },
            { "_al", z_u64 }
        };
        MbAbiTypeId wrap = mb_abi_add_struct(&ctx, "WrapNz32", mb_repr_transparent(),
                                             good_fields, 3u);
        MbAbiTypeId opt_wrap = mb_abi_add_option(&ctx, wrap);
        MbAbiTypeId bad1 = mb_abi_add_struct(&ctx, "BadTrans1", mb_repr_transparent(),
                                             bad_two_data, 2u);
        MbAbiTypeId bad2 = mb_abi_add_struct(&ctx, "BadTrans2", mb_repr_transparent(),
                                             bad_aligned_zst, 2u);

        CHECK(mb_layout_compute(&ctx, wrap, &lay) == MB_LAY_OK, "transparent ok");
        CHECK_EQ_U64(lay->size, 4, "transparent size");
        CHECK_EQ_U64(lay->align, 4, "transparent align");
        CHECK(lay->niche.present && lay->niche.niche_count == 1, "transparent preserves niche");

        CHECK(mb_layout_compute(&ctx, opt_wrap, &lay) == MB_LAY_OK, "Option<WrapNz32>");
        CHECK_EQ_U64(lay->size, 4, "Option<WrapNz32> niche-optimized to 4 bytes");

        CHECK(mb_layout_compute(&ctx, bad1, &lay) == MB_LAY_ERR_TRANSPARENT_MULTI_FIELD,
              "transparent rejects >1 non-ZST field");
        CHECK(mb_layout_compute(&ctx, bad2, &lay) == MB_LAY_ERR_TRANSPARENT_MULTI_FIELD,
              "transparent rejects over-aligned ZST + data field");
    }

    /* #[repr(align(128))] Apple Silicon cache-line alignment */
    {
        MbAbiFieldDef f_cache[2] = {
            { "head", u64_ty },
            { "tail", u32_ty }
        };
        MbAbiTypeId arr130 = mb_abi_add_array(&ctx, u8_ty, UINT64_C(130));
        MbAbiFieldDef f_big[1] = { { "buf", arr130 } };
        MbAbiTypeId cl = mb_abi_add_struct(&ctx, "CacheLine",
                                           mb_repr_with_align(mb_repr_c(), UINT64_C(128)),
                                           f_cache, 2u);
        MbAbiTypeId cl_big = mb_abi_add_struct(&ctx, "CacheLineBig",
                                               mb_repr_with_align(mb_repr_c(), UINT64_C(128)),
                                               f_big, 1u);
        MbAbiTypeId cl_empty = mb_abi_add_struct(&ctx, "CacheLineZst",
                                                 mb_repr_with_align(mb_repr_c(), UINT64_C(128)),
                                                 NULL, 0u);
        MbAbiTypeId bad_al = mb_abi_add_struct(&ctx, "BadAlign",
                                               mb_repr_with_align(mb_repr_c(), UINT64_C(3)),
                                               f_cache, 2u);
        MbAbiTypeId bad_both = mb_abi_add_struct(&ctx, "BadAlignPacked",
                                                 mb_repr_with_packed(
                                                     mb_repr_with_align(mb_repr_c(), UINT64_C(128)),
                                                     UINT64_C(1)),
                                                 f_cache, 2u);

        CHECK(mb_layout_compute(&ctx, cl, &lay) == MB_LAY_OK, "align(128) struct");
        CHECK_EQ_U64(lay->align, 128, "align(128) align");
        CHECK_EQ_U64(lay->size, 128, "align(128) size rounded to 128");
        CHECK_EQ_U64(lay->field_offsets[0], 0, "align(128) field 0");
        CHECK_EQ_U64(lay->field_offsets[1], 8, "align(128) field 1");

        CHECK(mb_layout_compute(&ctx, cl_big, &lay) == MB_LAY_OK, "align(128) 130B struct");
        CHECK_EQ_U64(lay->size, 256, "align(128) 130B rounds to 256");

        CHECK(mb_layout_compute(&ctx, cl_empty, &lay) == MB_LAY_OK, "align(128) empty ZST");
        CHECK_EQ_U64(lay->size, 0, "align(128) empty ZST has size 0");
        CHECK_EQ_U64(lay->align, 128, "align(128) empty ZST has align 128");

        CHECK(mb_layout_compute(&ctx, bad_al, &lay) == MB_LAY_ERR_INVALID_REPR,
              "non-pow2 align rejected");
        CHECK(mb_layout_compute(&ctx, bad_both, &lay) == MB_LAY_ERR_INVALID_REPR,
              "align + packed together rejected");
    }

    /* #[repr(packed(1))], #[repr(packed(2))], #[repr(packed(4))] */
    {
        MbAbiFieldDef pf[3] = {
            { "a", u8_ty },
            { "b", u64_ty },
            { "c", u16_ty }
        };
        MbAbiFieldDef pf_small[2] = {
            { "a", u8_ty },
            { "b", u16_ty }
        };
        MbAbiTypeId p1 = mb_abi_add_struct(&ctx, "Packed1",
                                           mb_repr_with_packed(mb_repr_c(), UINT64_C(1)),
                                           pf, 3u);
        MbAbiTypeId p2 = mb_abi_add_struct(&ctx, "Packed2",
                                           mb_repr_with_packed(mb_repr_c(), UINT64_C(2)),
                                           pf, 3u);
        MbAbiTypeId p4 = mb_abi_add_struct(&ctx, "Packed4",
                                           mb_repr_with_packed(mb_repr_c(), UINT64_C(4)),
                                           pf_small, 2u);

        CHECK(mb_layout_compute(&ctx, p1, &lay) == MB_LAY_OK, "packed(1)");
        CHECK_EQ_U64(lay->align, 1, "packed(1) align");
        CHECK_EQ_U64(lay->size, 11, "packed(1) size");
        CHECK_EQ_U64(lay->field_offsets[0], 0, "packed(1) a");
        CHECK_EQ_U64(lay->field_offsets[1], 1, "packed(1) b");
        CHECK_EQ_U64(lay->field_offsets[2], 9, "packed(1) c");

        CHECK(mb_layout_compute(&ctx, p2, &lay) == MB_LAY_OK, "packed(2)");
        CHECK_EQ_U64(lay->align, 2, "packed(2) align");
        CHECK_EQ_U64(lay->size, 12, "packed(2) size");
        CHECK_EQ_U64(lay->field_offsets[0], 0, "packed(2) a");
        CHECK_EQ_U64(lay->field_offsets[1], 2, "packed(2) b");
        CHECK_EQ_U64(lay->field_offsets[2], 10, "packed(2) c");

        CHECK(mb_layout_compute(&ctx, p4, &lay) == MB_LAY_OK, "packed(4)");
        CHECK_EQ_U64(lay->align, 2, "packed(4) does not raise align above 2");
        CHECK_EQ_U64(lay->size, 4, "packed(4) size");
    }

    /* Union vs live C99 RefUnion */
    {
        MbAbiTypeId arr10 = mb_abi_add_array(&ctx, u8_ty, UINT64_C(10));
        MbAbiFieldDef uf[3] = {
            { "bytes", arr10 },
            { "word", u32_ty },
            { "wide", u64_ty }
        };
        MbAbiTypeId un = mb_abi_add_union(&ctx, "RefUnion", mb_repr_c(), uf, 3u);
        CHECK(mb_layout_compute(&ctx, un, &lay) == MB_LAY_OK, "union layout");
        CHECK_EQ_U64(lay->size, sizeof(RefUnion), "union matches C99 sizeof");
        CHECK_EQ_U64(lay->align, 8, "union align");
        CHECK_EQ_U64(lay->field_offsets[0], 0, "union offset 0");
        CHECK_EQ_U64(lay->field_offsets[1], 0, "union offset 1");
        CHECK_EQ_U64(lay->field_offsets[2], 0, "union offset 2");
        CHECK(!lay->niche.present, "union has no niche");
    }

    mb_abi_ctx_destroy(&ctx);
}

/* =========================================================================
 * 3. Enums (Unit, #[repr(u8)], #[repr(C)], #[repr(C, u8)], #[repr(Rust)])
 *    & Niche Optimization (Option<NonNull>, Option<NonZeroU32>, Option<bool>)
 * ========================================================================= */

static void test_enums_and_niches(void) {
    MbAbiCtx ctx;
    MbAbiCtx ctx32;
    MbAbiTypeId u8_ty, u16_ty, u32_ty, u64_ty, bool_ty, char_ty, unit_ty, never_ty;
    MbAbiTypeId nz32_ty, nz128_ty, nn_ty, ref_thin, ref_fat, raw_thin, fn_ty;
    const MbAbiLayout *lay = NULL;

    CHECK(mb_abi_ctx_init(&ctx, mb_abi_target_host()), "init host ctx");
    CHECK(mb_abi_ctx_init(&ctx32, mb_abi_target_wasm32()), "init wasm32 ctx");

    u8_ty = mb_abi_add_prim(&ctx, MB_ABI_PRIM_U8);
    u16_ty = mb_abi_add_prim(&ctx, MB_ABI_PRIM_U16);
    u32_ty = mb_abi_add_prim(&ctx, MB_ABI_PRIM_U32);
    u64_ty = mb_abi_add_prim(&ctx, MB_ABI_PRIM_U64);
    bool_ty = mb_abi_add_prim(&ctx, MB_ABI_PRIM_BOOL);
    char_ty = mb_abi_add_prim(&ctx, MB_ABI_PRIM_CHAR);
    unit_ty = mb_abi_add_prim(&ctx, MB_ABI_PRIM_UNIT);
    never_ty = mb_abi_add_prim(&ctx, MB_ABI_PRIM_NEVER);
    nz32_ty = mb_abi_add_prim(&ctx, MB_ABI_PRIM_NONZERO_U32);
    nz128_ty = mb_abi_add_prim(&ctx, MB_ABI_PRIM_NONZERO_U128);
    nn_ty = mb_abi_add_nonnull(&ctx, false);
    ref_thin = mb_abi_add_ref(&ctx, false);
    ref_fat = mb_abi_add_ref(&ctx, true);
    raw_thin = mb_abi_add_raw_ptr(&ctx, false);
    fn_ty = mb_abi_add_fn_ptr(&ctx);

    /* Niche-optimized Option<T> suite */
    {
        MbAbiTypeId opt_nn = mb_abi_add_option(&ctx, nn_ty);
        MbAbiTypeId opt_ref = mb_abi_add_option(&ctx, ref_thin);
        MbAbiTypeId opt_fat = mb_abi_add_option(&ctx, ref_fat);
        MbAbiTypeId opt_fn = mb_abi_add_option(&ctx, fn_ty);
        MbAbiTypeId opt_nz32 = mb_abi_add_option(&ctx, nz32_ty);
        MbAbiTypeId opt_opt_nz32 = mb_abi_add_option(&ctx, opt_nz32);
        MbAbiTypeId opt_nz128 = mb_abi_add_option(&ctx, nz128_ty);
        MbAbiTypeId opt_bool = mb_abi_add_option(&ctx, bool_ty);
        MbAbiTypeId opt_opt_bool = mb_abi_add_option(&ctx, opt_bool);
        MbAbiTypeId opt_char = mb_abi_add_option(&ctx, char_ty);
        MbAbiTypeId opt_opt_char = mb_abi_add_option(&ctx, opt_char);
        MbAbiTypeId opt_raw = mb_abi_add_option(&ctx, raw_thin);
        MbAbiTypeId mu_nz32 = mb_abi_add_maybe_uninit(&ctx, nz32_ty);
        MbAbiTypeId opt_mu_nz32 = mb_abi_add_option(&ctx, mu_nz32);
        MbAbiTypeId opt_unit = mb_abi_add_option(&ctx, unit_ty);
        MbAbiTypeId opt_never = mb_abi_add_option(&ctx, never_ty);
        MbAbiTypeId res_never = mb_abi_add_result(&ctx, u32_ty, never_ty);

        CHECK(mb_layout_compute(&ctx, opt_nn, &lay) == MB_LAY_OK, "Option<NonNull<u8>>");
        CHECK_EQ_U64(lay->size, 8, "Option<NonNull<u8>> == 8");
        CHECK_EQ_U64(lay->align, 8, "Option<NonNull<u8>> align == 8");
        CHECK(lay->tag_kind == MB_ENUM_TAG_NICHE, "Option<NonNull> niche tag");
        CHECK_EQ_U64(lay->variants[0].tag_encoding, 0, "Option<NonNull>::None == 0");

        CHECK(mb_layout_compute(&ctx, opt_ref, &lay) == MB_LAY_OK, "Option<&T>");
        CHECK_EQ_U64(lay->size, 8, "Option<&T> == 8");

        CHECK(mb_layout_compute(&ctx, opt_fat, &lay) == MB_LAY_OK, "Option<&str>");
        CHECK_EQ_U64(lay->size, 16, "Option<&str> == 16");

        CHECK(mb_layout_compute(&ctx, opt_fn, &lay) == MB_LAY_OK, "Option<fn()>");
        CHECK_EQ_U64(lay->size, 8, "Option<fn()> == 8");

        CHECK(mb_layout_compute(&ctx, opt_nz32, &lay) == MB_LAY_OK, "Option<NonZeroU32>");
        CHECK_EQ_U64(lay->size, 4, "Option<NonZeroU32> == 4");
        CHECK_EQ_U64(lay->align, 4, "Option<NonZeroU32> align == 4");
        CHECK(lay->tag_kind == MB_ENUM_TAG_NICHE, "Option<NonZeroU32> niche tag");
        CHECK_EQ_U64(lay->variants[0].tag_encoding, 0, "Option<NonZeroU32>::None == 0");
        CHECK(!lay->niche.present, "Option<NonZeroU32> exhausts single niche");

        CHECK(mb_layout_compute(&ctx, opt_opt_nz32, &lay) == MB_LAY_OK, "Option<Option<NonZeroU32>>");
        CHECK_EQ_U64(lay->size, 8, "Option<Option<NonZeroU32>> == 8");
        CHECK(lay->tag_kind == MB_ENUM_TAG_DIRECT, "Option<Option<NonZeroU32>> needs direct tag");

        CHECK(mb_layout_compute(&ctx, opt_nz128, &lay) == MB_LAY_OK, "Option<NonZeroU128>");
        CHECK_EQ_U64(lay->size, 16, "Option<NonZeroU128> == 16");
        CHECK(lay->tag_kind == MB_ENUM_TAG_NICHE, "Option<NonZeroU128> niche tag");

        CHECK(mb_layout_compute(&ctx, opt_bool, &lay) == MB_LAY_OK, "Option<bool>");
        CHECK_EQ_U64(lay->size, 1, "Option<bool> == 1");
        CHECK_EQ_U64(lay->align, 1, "Option<bool> align == 1");
        CHECK(lay->tag_kind == MB_ENUM_TAG_NICHE, "Option<bool> niche tag");
        CHECK_EQ_U64(lay->variants[0].tag_encoding, 2, "Option<bool>::None == 2");
        CHECK(lay->niche.present && lay->niche.niche_count == 253, "Option<bool> keeps 253 niches");

        CHECK(mb_layout_compute(&ctx, opt_opt_bool, &lay) == MB_LAY_OK, "Option<Option<bool>>");
        CHECK_EQ_U64(lay->size, 1, "Option<Option<bool>> == 1");
        CHECK_EQ_U64(lay->variants[0].tag_encoding, 3, "Option<Option<bool>>::None == 3");

        CHECK(mb_layout_compute(&ctx, opt_char, &lay) == MB_LAY_OK, "Option<char>");
        CHECK_EQ_U64(lay->size, 4, "Option<char> == 4");
        CHECK_EQ_U64(lay->variants[0].tag_encoding, UINT64_C(0x110000), "Option<char>::None == 0x110000");

        CHECK(mb_layout_compute(&ctx, opt_opt_char, &lay) == MB_LAY_OK, "Option<Option<char>>");
        CHECK_EQ_U64(lay->size, 4, "Option<Option<char>> == 4");

        CHECK(mb_layout_compute(&ctx, opt_raw, &lay) == MB_LAY_OK, "Option<*const u8>");
        CHECK_EQ_U64(lay->size, 16, "Option<*const u8> == 16 (no niche)");

        CHECK(mb_layout_compute(&ctx, opt_mu_nz32, &lay) == MB_LAY_OK, "Option<MaybeUninit<NonZeroU32>>");
        CHECK_EQ_U64(lay->size, 8, "MaybeUninit strips niche so Option is 8");

        CHECK(mb_layout_compute(&ctx, opt_unit, &lay) == MB_LAY_OK, "Option<()>");
        CHECK_EQ_U64(lay->size, 1, "Option<()> == 1");

        CHECK(mb_layout_compute(&ctx, opt_never, &lay) == MB_LAY_OK, "Option<!>");
        CHECK_EQ_U64(lay->size, 0, "Option<!> == 0 (uninhabited variant eliminated)");

        CHECK(mb_layout_compute(&ctx, res_never, &lay) == MB_LAY_OK, "Result<u32, !>");
        CHECK_EQ_U64(lay->size, 4, "Result<u32, !> == 4");
        CHECK(lay->tag_kind == MB_ENUM_TAG_NONE, "Result<u32, !> has no tag");
    }

    /* Niche propagation through #[repr(C)] struct (like Slice { ptr: NonNull<u8>, len: usize }) */
    {
        MbAbiFieldDef sf[2] = {
            { "ptr", nn_ty },
            { "len", mb_abi_add_prim(&ctx, MB_ABI_PRIM_USIZE) }
        };
        MbAbiTypeId slice_st = mb_abi_add_struct(&ctx, "NonNullSlice", mb_repr_c(), sf, 2u);
        MbAbiTypeId opt_slice = mb_abi_add_option(&ctx, slice_st);
        CHECK(mb_layout_compute(&ctx, opt_slice, &lay) == MB_LAY_OK, "Option<NonNullSlice>");
        CHECK_EQ_U64(lay->size, 16, "Option<NonNullSlice> == 16");
        CHECK(lay->tag_kind == MB_ENUM_TAG_NICHE && lay->tag_offset == 0,
              "niche propagated at offset 0");
    }

    /* wasm32 Option<NonNull<u8>> == 4 and Option<&str> == 8 */
    {
        MbAbiTypeId nn32 = mb_abi_add_nonnull(&ctx32, false);
        MbAbiTypeId fat32 = mb_abi_add_ref(&ctx32, true);
        MbAbiTypeId opt_nn32 = mb_abi_add_option(&ctx32, nn32);
        MbAbiTypeId opt_fat32 = mb_abi_add_option(&ctx32, fat32);
        CHECK(mb_layout_compute(&ctx32, opt_nn32, &lay) == MB_LAY_OK, "wasm32 Option<NonNull>");
        CHECK_EQ_U64(lay->size, 4, "wasm32 Option<NonNull> == 4");
        CHECK(mb_layout_compute(&ctx32, opt_fat32, &lay) == MB_LAY_OK, "wasm32 Option<&str>");
        CHECK_EQ_U64(lay->size, 8, "wasm32 Option<&str> == 8");
    }

    /* Unit-only enums: Rust, #[repr(u8)], #[repr(C)], explicit discriminants */
    {
        MbAbiVariantDef v3[3] = {
            { "R", NULL, 0u, false, INT64_C(0) },
            { "G", NULL, 0u, false, INT64_C(0) },
            { "B", NULL, 0u, false, INT64_C(0) }
        };
        MbAbiVariantDef v_wide[2] = {
            { "Low",  NULL, 0u, true, INT64_C(0) },
            { "High", NULL, 0u, true, INT64_C(300) }
        };
        MbAbiTypeId e_rust = mb_abi_add_enum(&ctx, "ColorRust", mb_repr_rust(), v3, 3u);
        MbAbiTypeId e_u8 = mb_abi_add_enum(&ctx, "ColorU8", mb_repr_int(MB_ABI_PRIM_U8), v3, 3u);
        MbAbiTypeId e_c = mb_abi_add_enum(&ctx, "ColorC", mb_repr_c(), v3, 3u);
        MbAbiTypeId e_wide = mb_abi_add_enum(&ctx, "WideDisc", mb_repr_rust(), v_wide, 2u);
        MbAbiTypeId opt_color = mb_abi_add_option(&ctx, e_u8);
        MbAbiTypeId e_void = mb_abi_add_enum(&ctx, "Void", mb_repr_rust(), NULL, 0u);
        MbAbiTypeId e_single = mb_abi_add_enum(&ctx, "Single", mb_repr_rust(), v3, 1u);

        CHECK(mb_layout_compute(&ctx, e_rust, &lay) == MB_LAY_OK, "unit Rust enum");
        CHECK_EQ_U64(lay->size, 1, "unit Rust enum size 1");
        CHECK(mb_layout_compute(&ctx, e_u8, &lay) == MB_LAY_OK, "unit u8 enum");
        CHECK_EQ_U64(lay->size, 1, "unit u8 enum size 1");
        CHECK(mb_layout_compute(&ctx, opt_color, &lay) == MB_LAY_OK, "Option<ColorU8>");
        CHECK_EQ_U64(lay->size, 1, "Option<ColorU8> niche-optimized to 1 byte");
        CHECK(mb_layout_compute(&ctx, e_c, &lay) == MB_LAY_OK, "unit C enum");
        CHECK_EQ_U64(lay->size, 4, "unit C enum size 4");
        CHECK(mb_layout_compute(&ctx, e_wide, &lay) == MB_LAY_OK, "wide disc enum");
        CHECK_EQ_U64(lay->size, 2, "disc 300 needs 2-byte tag");
        CHECK(mb_layout_compute(&ctx, e_void, &lay) == MB_LAY_OK, "empty Void enum");
        CHECK(lay->size == 0 && lay->is_uninhabited, "Void is 0-byte uninhabited");
        CHECK(mb_layout_compute(&ctx, e_single, &lay) == MB_LAY_OK, "single-variant Rust enum");
        CHECK_EQ_U64(lay->size, 0, "single-variant Rust enum is 0 bytes");
    }

    /* Data-carrying #[repr(u8)] vs #[repr(C, u8)] exact layout difference */
    {
        MbAbiFieldDef fa[3] = { { "f0", u8_ty }, { "f1", u8_ty }, { "f2", u8_ty } };
        MbAbiFieldDef fb[1] = { { "g0", u16_ty } };
        MbAbiVariantDef vars[2] = {
            { "A", fa, 3u, false, INT64_C(0) },
            { "B", fb, 1u, false, INT64_C(0) }
        };
        MbAbiTypeId e_u8 = mb_abi_add_enum(&ctx, "SmallU8", mb_repr_int(MB_ABI_PRIM_U8), vars, 2u);
        MbAbiTypeId e_cu8 = mb_abi_add_enum(&ctx, "SmallCU8", mb_repr_c_int(MB_ABI_PRIM_U8), vars, 2u);

        CHECK(mb_layout_compute(&ctx, e_u8, &lay) == MB_LAY_OK, "repr(u8) data enum");
        CHECK_EQ_U64(lay->size, 4, "repr(u8) SmallU8 size == 4");
        CHECK_EQ_U64(lay->align, 2, "repr(u8) SmallU8 align == 2");
        CHECK_EQ_U64(lay->variants[0].field_offsets[0], 1, "repr(u8) A.f0 at offset 1");
        CHECK_EQ_U64(lay->variants[1].field_offsets[0], 2, "repr(u8) B.g0 at offset 2");

        CHECK(mb_layout_compute(&ctx, e_cu8, &lay) == MB_LAY_OK, "repr(C, u8) data enum");
        CHECK_EQ_U64(lay->size, 6, "repr(C, u8) SmallCU8 size == 6");
        CHECK_EQ_U64(lay->align, 2, "repr(C, u8) SmallCU8 align == 2");
        CHECK_EQ_U64(lay->variants[0].field_offsets[0], 2, "repr(C, u8) A.f0 at offset 2");
        CHECK_EQ_U64(lay->variants[1].field_offsets[0], 2, "repr(C, u8) B.g0 at offset 2");
    }

    /* Data-carrying #[repr(C)] enum vs live C99 RefCEnumTagged */
    {
        MbAbiFieldDef va[2] = { { "x", u8_ty }, { "y", u32_ty } };
        MbAbiFieldDef vb[2] = { { "p", u64_ty }, { "q", u8_ty } };
        MbAbiVariantDef vars[2] = {
            { "A", va, 2u, false, INT64_C(0) },
            { "B", vb, 2u, false, INT64_C(0) }
        };
        MbAbiTypeId ce = mb_abi_add_enum(&ctx, "RefCEnumTagged", mb_repr_c(), vars, 2u);
        uint64_t voff = UINT64_C(0);
        CHECK(mb_layout_compute(&ctx, ce, &lay) == MB_LAY_OK, "repr(C) tagged union");
        CHECK_EQ_U64(lay->size, sizeof(RefCEnumTagged), "repr(C) enum matches C99 tagged union sizeof");
        CHECK_EQ_U64(lay->variants[0].field_offsets[0],
                     offsetof(RefCEnumTagged, payload.a.x), "repr(C) A.x matches C99 offsetof");
        CHECK_EQ_U64(lay->variants[0].field_offsets[1],
                     offsetof(RefCEnumTagged, payload.a.y), "repr(C) A.y matches C99 offsetof");
        CHECK_EQ_U64(lay->variants[1].field_offsets[0],
                     offsetof(RefCEnumTagged, payload.b.p), "repr(C) B.p matches C99 offsetof");
        CHECK_EQ_U64(lay->variants[1].field_offsets[1],
                     offsetof(RefCEnumTagged, payload.b.q), "repr(C) B.q matches C99 offsetof");
        CHECK(mb_layout_offset_of(lay, "A.y", &voff) == MB_LAY_OK, "enum variant offset_of A.y");
        CHECK_EQ_U64(voff, offsetof(RefCEnumTagged, payload.a.y), "offset_of A.y matches C99");
        CHECK(mb_layout_offset_of(lay, "B.q", &voff) == MB_LAY_OK, "enum variant offset_of B.q");
        CHECK_EQ_U64(voff, offsetof(RefCEnumTagged, payload.b.q), "offset_of B.q matches C99");
    }

    /* Multi-unit niche enum: enum Tri { Data(bool), Empty1, Empty2 } == 1 */
    {
        MbAbiFieldDef fd[1] = { { "v", bool_ty } };
        MbAbiVariantDef vars[3] = {
            { "Data",   fd,   1u, false, INT64_C(0) },
            { "Empty1", NULL, 0u, false, INT64_C(0) },
            { "Empty2", NULL, 0u, false, INT64_C(0) }
        };
        MbAbiTypeId tri = mb_abi_add_enum(&ctx, "Tri", mb_repr_rust(), vars, 3u);
        CHECK(mb_layout_compute(&ctx, tri, &lay) == MB_LAY_OK, "Tri enum");
        CHECK_EQ_U64(lay->size, 1, "Tri enum folds 2 unit variants into bool niche");
        CHECK(lay->tag_kind == MB_ENUM_TAG_NICHE, "Tri uses niche tag");
        CHECK_EQ_U64(lay->variants[1].tag_encoding, 2, "Tri::Empty1 == 2");
        CHECK_EQ_U64(lay->variants[2].tag_encoding, 3, "Tri::Empty2 == 3");
    }

    /* Single-variant #[repr(transparent)] enum & #[repr(transparent)] union */
    {
        MbAbiFieldDef f1[2] = { { "x", nz32_ty }, { "_u", unit_ty } };
        MbAbiVariantDef v1[1] = { { "Only", f1, 2u, false, INT64_C(0) } };
        MbAbiTypeId te = mb_abi_add_enum(&ctx, "TransEnum", mb_repr_transparent(), v1, 1u);
        MbAbiTypeId opt_te = mb_abi_add_option(&ctx, te);
        MbAbiTypeId tu = mb_abi_add_union(&ctx, "TransUnion", mb_repr_transparent(), f1, 2u);
        MbAbiTypeId opt_tu = mb_abi_add_option(&ctx, tu);

        CHECK(mb_layout_compute(&ctx, te, &lay) == MB_LAY_OK, "transparent enum");
        CHECK_EQ_U64(lay->size, 4, "transparent enum size 4");
        CHECK(lay->niche.present, "transparent enum preserves niche");
        CHECK(mb_layout_compute(&ctx, opt_te, &lay) == MB_LAY_OK, "Option<TransEnum>");
        CHECK_EQ_U64(lay->size, 4, "Option<TransEnum> == 4");

        CHECK(mb_layout_compute(&ctx, tu, &lay) == MB_LAY_OK, "transparent union");
        CHECK_EQ_U64(lay->size, 4, "transparent union size 4");
        CHECK(!lay->niche.present, "transparent union suppresses niche");
        CHECK(mb_layout_compute(&ctx, opt_tu, &lay) == MB_LAY_OK, "Option<TransUnion>");
        CHECK_EQ_U64(lay->size, 8, "Option<TransUnion> == 8");
    }

    /* Compact #[repr(Rust)] data enum gap-filling & tag-niche propagation */
    {
        MbAbiFieldDef va[2] = { { "a", u8_ty }, { "b", u64_ty } };
        MbAbiFieldDef vb[1] = { { "c", u32_ty } };
        MbAbiVariantDef vars[2] = {
            { "A", va, 2u, false, INT64_C(0) },
            { "B", vb, 1u, false, INT64_C(0) }
        };
        MbAbiTypeId er = mb_abi_add_enum(&ctx, "CompactRust", mb_repr_rust(), vars, 2u);
        MbAbiTypeId opt_er = mb_abi_add_option(&ctx, er);

        CHECK(mb_layout_compute(&ctx, er, &lay) == MB_LAY_OK, "compact Rust enum");
        CHECK_EQ_U64(lay->size, 16, "A(u8, u64) | B(u32) packs into 16 bytes");
        CHECK_EQ_U64(lay->align, 8, "align 8");
        CHECK_EQ_U64(lay->variants[0].field_offsets[0], 1, "u8 packed into gap at offset 1");
        CHECK_EQ_U64(lay->variants[0].field_offsets[1], 8, "u64 at offset 8");

        CHECK(mb_layout_compute(&ctx, opt_er, &lay) == MB_LAY_OK, "Option<CompactRust>");
        CHECK_EQ_U64(lay->size, 16, "Option<CompactRust> reuses tag niche -> still 16 bytes");
    }

    /* Invalid enum reprs: packed enum, out-of-range discriminant, duplicate discriminant */
    {
        MbAbiVariantDef v_dup[2] = {
            { "A", NULL, 0u, true, INT64_C(5) },
            { "B", NULL, 0u, true, INT64_C(5) }
        };
        MbAbiVariantDef v_oob[1] = {
            { "Big", NULL, 0u, true, INT64_C(256) }
        };
        MbAbiTypeId bad_packed = mb_abi_add_enum(&ctx, "PackedEnum",
                                                 mb_repr_with_packed(mb_repr_rust(), UINT64_C(1)),
                                                 v_oob, 1u);
        MbAbiTypeId bad_dup = mb_abi_add_enum(&ctx, "DupEnum", mb_repr_rust(), v_dup, 2u);
        MbAbiTypeId bad_oob = mb_abi_add_enum(&ctx, "OobEnum", mb_repr_int(MB_ABI_PRIM_U8),
                                              v_oob, 1u);
        CHECK(mb_layout_compute(&ctx, bad_packed, &lay) == MB_LAY_ERR_INVALID_REPR,
              "packed enum rejected");
        CHECK(mb_layout_compute(&ctx, bad_dup, &lay) == MB_LAY_ERR_INVALID_REPR,
              "duplicate discriminant rejected");
        CHECK(mb_layout_compute(&ctx, bad_oob, &lay) == MB_LAY_ERR_OVERFLOW,
              "discriminant 256 overflows repr(u8)");
    }

    mb_abi_ctx_destroy(&ctx);
    mb_abi_ctx_destroy(&ctx32);
}

/* =========================================================================
 * 4. Nested offset_of!(T, a.b.c), transmute<A, B>, & C99 Static Assert Emitter
 * ========================================================================= */

static void test_offset_of_transmute_and_c99_asserts(void) {
    MbAbiCtx ctx;
    MbAbiTypeId u8_ty, u16_ty, u32_ty, u64_ty, f32_ty, nz32_ty;
    MbAbiTypeId inner_ty, mid_ty, arr3_ty, outer_ty;
    const MbAbiLayout *outer_lay = NULL;
    uint64_t off = UINT64_C(0);

    CHECK(mb_abi_ctx_init(&ctx, mb_abi_target_host()), "init host ctx");
    u8_ty = mb_abi_add_prim(&ctx, MB_ABI_PRIM_U8);
    u16_ty = mb_abi_add_prim(&ctx, MB_ABI_PRIM_U16);
    u32_ty = mb_abi_add_prim(&ctx, MB_ABI_PRIM_U32);
    u64_ty = mb_abi_add_prim(&ctx, MB_ABI_PRIM_U64);
    f32_ty = mb_abi_add_prim(&ctx, MB_ABI_PRIM_F32);
    nz32_ty = mb_abi_add_prim(&ctx, MB_ABI_PRIM_NONZERO_U32);

    /* Build RefInner, RefMid, RefOuter mirroring the live C99 structs */
    {
        MbAbiFieldDef fi[3] = {
            { "tag", u16_ty },
            { "value", u32_ty },
            { "flags", u8_ty }
        };
        MbAbiFieldDef fm[3];
        MbAbiFieldDef fo[3];

        inner_ty = mb_abi_add_struct(&ctx, "RefInner", mb_repr_c(), fi, 3u);
        fm[0].name = "lead";  fm[0].type_id = u8_ty;
        fm[1].name = "inner"; fm[1].type_id = inner_ty;
        fm[2].name = "tail";  fm[2].type_id = u64_ty;
        mid_ty = mb_abi_add_struct(&ctx, "RefMid", mb_repr_c(), fm, 3u);

        arr3_ty = mb_abi_add_array(&ctx, inner_ty, UINT64_C(3));
        fo[0].name = "id";    fo[0].type_id = u32_ty;
        fo[1].name = "mid";   fo[1].type_id = mid_ty;
        fo[2].name = "items"; fo[2].type_id = arr3_ty;
        outer_ty = mb_abi_add_struct(&ctx, "RefOuter", mb_repr_c(), fo, 3u);
    }

    CHECK(mb_layout_compute(&ctx, outer_ty, &outer_lay) == MB_LAY_OK, "compute RefOuter");
    CHECK_EQ_U64(outer_lay->size, sizeof(RefOuter), "RefOuter matches C99 sizeof");

    /* Nested offset_of a.b.c compared directly against live C99 offsetof! */
    CHECK(mb_layout_offset_of(outer_lay, "id", &off) == MB_LAY_OK, "offset_of id");
    CHECK_EQ_U64(off, offsetof(RefOuter, id), "id matches C99");

    CHECK(mb_layout_offset_of(outer_lay, "mid.lead", &off) == MB_LAY_OK, "offset_of mid.lead");
    CHECK_EQ_U64(off, offsetof(RefOuter, mid.lead), "mid.lead matches C99");

    CHECK(mb_layout_offset_of(outer_lay, "mid.inner.value", &off) == MB_LAY_OK,
          "offset_of mid.inner.value");
    CHECK_EQ_U64(off, offsetof(RefOuter, mid.inner.value), "mid.inner.value matches C99");

    CHECK(mb_layout_offset_of(outer_lay, "mid.inner.flags", &off) == MB_LAY_OK,
          "offset_of mid.inner.flags");
    CHECK_EQ_U64(off, offsetof(RefOuter, mid.inner.flags), "mid.inner.flags matches C99");

    CHECK(mb_layout_offset_of(outer_lay, "mid.tail", &off) == MB_LAY_OK, "offset_of mid.tail");
    CHECK_EQ_U64(off, offsetof(RefOuter, mid.tail), "mid.tail matches C99");

    CHECK(mb_layout_offset_of(outer_lay, "items.2.value", &off) == MB_LAY_OK,
          "offset_of items.2.value");
    CHECK_EQ_U64(off, offsetof(RefOuter, items[2].value), "items[2].value matches C99");

    /* Malformed / unknown offset_of paths */
    CHECK(mb_layout_offset_of(outer_lay, "", &off) == MB_LAY_ERR_EMPTY_PATH, "empty path");
    CHECK(mb_layout_offset_of(outer_lay, ".mid", &off) == MB_LAY_ERR_EMPTY_PATH, "leading dot");
    CHECK(mb_layout_offset_of(outer_lay, "mid.", &off) == MB_LAY_ERR_EMPTY_PATH, "trailing dot");
    CHECK(mb_layout_offset_of(outer_lay, "mid..tail", &off) == MB_LAY_ERR_EMPTY_PATH, "double dot");
    CHECK(mb_layout_offset_of(outer_lay, "mid.nope", &off) == MB_LAY_ERR_UNKNOWN_FIELD,
          "unknown field");
    CHECK(mb_layout_offset_of(outer_lay, "items.3.value", &off) == MB_LAY_ERR_UNKNOWN_FIELD,
          "oob array index");
    CHECK(mb_layout_offset_of(outer_lay, "id.sub", &off) == MB_LAY_ERR_NOT_AGGREGATE,
          "traverse primitive");

    /* Tuple nested offset_of */
    {
        MbAbiTypeId elems[2];
        MbAbiTypeId tup;
        elems[0] = u8_ty;
        elems[1] = u64_ty;
        tup = mb_abi_add_tuple(&ctx, elems, 2u);
        CHECK(mb_layout_offset_of_by_id(&ctx, tup, "1", &off) == MB_LAY_OK, "tuple .1");
        CHECK_EQ_U64(off, 0, "tuple repr(Rust) puts u64 at 0");
        CHECK(mb_layout_offset_of_by_id(&ctx, tup, "0", &off) == MB_LAY_OK, "tuple .0");
        CHECK_EQ_U64(off, 8, "tuple repr(Rust) puts u8 at 8");
    }

    /* transmute<A, B> match & mismatch checks */
    {
        MbTransmuteReport rep;
        MbAbiTypeId arr4 = mb_abi_add_array(&ctx, u8_ty, UINT64_C(4));
        MbAbiTypeId opt_nz32 = mb_abi_add_option(&ctx, nz32_ty);
        MbAbiTypeId opt_u32 = mb_abi_add_option(&ctx, u32_ty);

        CHECK(mb_layout_check_transmute(&ctx, f32_ty, u32_ty, &rep) == MB_LAY_OK,
              "transmute<f32, u32> ok");
        CHECK(rep.size_matches && rep.align_compatible && rep.src_size == 4 && rep.dst_size == 4,
              "transmute<f32, u32> report");

        CHECK(mb_layout_check_transmute(&ctx, opt_nz32, u32_ty, &rep) == MB_LAY_OK,
              "transmute<Option<NonZeroU32>, u32> ok");

        CHECK(mb_layout_check_transmute(&ctx, arr4, u32_ty, &rep) == MB_LAY_OK,
              "transmute<[u8; 4], u32> size matches");
        CHECK(rep.size_matches && !rep.align_compatible,
              "transmute<[u8; 4], u32> reports lower src align");

        CHECK(mb_layout_check_transmute(&ctx, u32_ty, u64_ty, &rep) ==
                  MB_LAY_ERR_TRANSMUTE_SIZE_MISMATCH,
              "transmute<u32, u64> rejected");
        CHECK(!rep.size_matches && rep.src_size == 4 && rep.dst_size == 8,
              "mismatch report populated");

        CHECK(mb_layout_check_transmute(&ctx, opt_nz32, opt_u32, &rep) ==
                  MB_LAY_ERR_TRANSMUTE_SIZE_MISMATCH,
              "transmute<Option<NonZeroU32>, Option<u32>> rejected (4 vs 8)");
    }

    /* C99 static assert emitter */
    {
        MbAbiFieldDef fields[4] = {
            { "a", u8_ty },
            { "b", u64_ty },
            { "c", u16_ty },
            { "d", u8_ty }
        };
        MbAbiTypeId foo_ty = mb_abi_add_struct(&ctx, "Foo", mb_repr_c(), fields, 4u);
        size_t needed = 0u;
        char buf[1024];
        char tiny[16];
        const char *expected =
            "typedef char mb_assert_size_Foo[(sizeof(Foo) == 24) ? 1 : -1];\n"
            "typedef char mb_assert_offset_Foo_a[(offsetof(Foo, a) == 0) ? 1 : -1];\n"
            "typedef char mb_assert_offset_Foo_b[(offsetof(Foo, b) == 8) ? 1 : -1];\n"
            "typedef char mb_assert_offset_Foo_c[(offsetof(Foo, c) == 16) ? 1 : -1];\n"
            "typedef char mb_assert_offset_Foo_d[(offsetof(Foo, d) == 18) ? 1 : -1];\n";

        CHECK(mb_layout_emit_c99_asserts(&ctx, foo_ty, "Foo", NULL, 0u, &needed) == MB_LAY_OK,
              "size query ok");
        CHECK_EQ_U64(needed, strlen(expected), "exact required byte length");

        CHECK(mb_layout_emit_c99_asserts(&ctx, foo_ty, "Foo", tiny, sizeof(tiny), &needed) ==
                  MB_LAY_ERR_BUF_TOO_SMALL,
              "small buffer returns BUF_TOO_SMALL");
        CHECK(tiny[sizeof(tiny) - 1u] == '\0', "small buffer still NUL-terminated");

        CHECK(mb_layout_emit_c99_asserts(&ctx, foo_ty, "Foo", buf, sizeof(buf), &needed) ==
                  MB_LAY_OK,
              "emit C99 asserts ok");
        CHECK(strcmp(buf, expected) == 0, "emitted C99 asserts match exact expected output");

        /* Space-sanitized C type name (`struct RefCStruct`) */
        CHECK(mb_layout_emit_c99_asserts(&ctx, foo_ty, "struct RefCStruct", buf, sizeof(buf),
                                         &needed) == MB_LAY_OK,
              "emit C99 asserts for struct tag ok");
        CHECK(strstr(buf, "typedef char mb_assert_size_struct_RefCStruct[(sizeof(struct RefCStruct) == 24) ? 1 : -1];\n") != NULL,
              "struct tag sanitized cleanly");
        CHECK(strcmp(mb_lay_err_str(MB_LAY_ERR_CYCLE), "recursive value type cycle") == 0,
              "err_str works");
    }

    mb_abi_ctx_destroy(&ctx);
}

/* =========================================================================
 * 5. Overflow, Cycle, Incomplete Type, and Indirection Cycle-Breaking Guards
 * ========================================================================= */

static void test_overflow_and_cycle_guards(void) {
    MbAbiCtx ctx64;
    MbAbiCtx ctx32;
    const MbAbiLayout *lay = NULL;
    MbAbiTypeId u8_64, u64_64, u8_32;

    CHECK(mb_abi_ctx_init(&ctx64, mb_abi_target_aarch64_darwin()), "init 64 ctx");
    CHECK(mb_abi_ctx_init(&ctx32, mb_abi_target_wasm32()), "init 32 ctx");

    u8_64 = mb_abi_add_prim(&ctx64, MB_ABI_PRIM_U8);
    u64_64 = mb_abi_add_prim(&ctx64, MB_ABI_PRIM_U64);
    u8_32 = mb_abi_add_prim(&ctx32, MB_ABI_PRIM_U8);

    /* Array multiplication overflow & target isize::MAX limit */
    {
        MbAbiTypeId huge_mul = mb_abi_add_array(&ctx64, u64_64, UINT64_C(0x2000000000000000));
        MbAbiTypeId huge_isize = mb_abi_add_array(&ctx64, u8_64, UINT64_C(0x8000000000000000));
        MbAbiTypeId big32_on_64 = mb_abi_add_array(&ctx64, u8_64, UINT64_C(0x80000000));
        MbAbiTypeId big32_on_32 = mb_abi_add_array(&ctx32, u8_32, UINT64_C(0x80000000));

        CHECK(mb_layout_compute(&ctx64, huge_mul, &lay) == MB_LAY_ERR_OVERFLOW,
              "u64 array mul overflow");
        CHECK(mb_layout_compute(&ctx64, huge_isize, &lay) == MB_LAY_ERR_OVERFLOW,
              "u8 array > isize::MAX on 64-bit");
        CHECK(mb_layout_compute(&ctx64, big32_on_64, &lay) == MB_LAY_OK,
              "2 GiB array ok on 64-bit");
        CHECK_EQ_U64(lay->size, UINT64_C(0x80000000), "2 GiB size on 64-bit");
        CHECK(mb_layout_compute(&ctx32, big32_on_32, &lay) == MB_LAY_ERR_OVERFLOW,
              "2 GiB array overflows isize::MAX on wasm32");
    }

    /* Struct addition overflow */
    {
        MbAbiTypeId half = mb_abi_add_array(&ctx64, u8_64, UINT64_C(0x5000000000000000));
        MbAbiFieldDef f[2] = { { "a", half }, { "b", half } };
        MbAbiTypeId bad_sum = mb_abi_add_struct(&ctx64, "BadSum", mb_repr_c(), f, 2u);
        CHECK(mb_layout_compute(&ctx64, bad_sum, &lay) == MB_LAY_ERR_OVERFLOW,
              "struct field sum overflow");
    }

    /* Direct self-recursive struct cycle */
    {
        MbAbiTypeId loop_id = mb_abi_declare_type(&ctx64, "Loop");
        MbAbiFieldDef f[1] = { { "self_val", loop_id } };
        CHECK(mb_abi_define_struct(&ctx64, loop_id, mb_repr_c(), f, 1u) == MB_LAY_OK,
              "define Loop");
        CHECK(mb_layout_compute(&ctx64, loop_id, &lay) == MB_LAY_ERR_CYCLE,
              "direct recursive struct -> CYCLE");
        /* Calling again must still cleanly report CYCLE (state reset on unwind). */
        CHECK(mb_layout_compute(&ctx64, loop_id, &lay) == MB_LAY_ERR_CYCLE,
              "repeated query still reports CYCLE");
    }

    /* Mutual recursion cycle: A -> B -> A */
    {
        MbAbiTypeId a_id = mb_abi_declare_type(&ctx64, "MutA");
        MbAbiTypeId b_id = mb_abi_declare_type(&ctx64, "MutB");
        MbAbiFieldDef fa[1] = { { "b", b_id } };
        MbAbiFieldDef fb[1] = { { "a", a_id } };
        CHECK(mb_abi_define_struct(&ctx64, a_id, mb_repr_rust(), fa, 1u) == MB_LAY_OK, "def A");
        CHECK(mb_abi_define_struct(&ctx64, b_id, mb_repr_rust(), fb, 1u) == MB_LAY_OK, "def B");
        CHECK(mb_layout_compute(&ctx64, a_id, &lay) == MB_LAY_ERR_CYCLE,
              "mutual recursion A -> B -> A -> CYCLE");
    }

    /* Recursive value enum cycle: enum List { Cons(u64, List), Nil } */
    {
        MbAbiTypeId list_id = mb_abi_declare_type(&ctx64, "List");
        MbAbiFieldDef cons_f[2] = { { "head", u64_64 }, { "tail", list_id } };
        MbAbiVariantDef vars[2] = {
            { "Cons", cons_f, 2u, false, INT64_C(0) },
            { "Nil",  NULL,   0u, false, INT64_C(0) }
        };
        CHECK(mb_abi_define_enum(&ctx64, list_id, mb_repr_rust(), vars, 2u) == MB_LAY_OK,
              "def recursive List");
        CHECK(mb_layout_compute(&ctx64, list_id, &lay) == MB_LAY_ERR_CYCLE,
              "recursive value enum -> CYCLE");
    }

    /* Recursive array cycle: struct BadArr { x: [BadArr; 1] } */
    {
        MbAbiTypeId bad_arr_st = mb_abi_declare_type(&ctx64, "BadArr");
        MbAbiTypeId arr1 = mb_abi_add_array(&ctx64, bad_arr_st, UINT64_C(1));
        MbAbiFieldDef f[1] = { { "x", arr1 } };
        CHECK(mb_abi_define_struct(&ctx64, bad_arr_st, mb_repr_c(), f, 1u) == MB_LAY_OK,
              "def BadArr");
        CHECK(mb_layout_compute(&ctx64, bad_arr_st, &lay) == MB_LAY_ERR_CYCLE,
              "recursive array -> CYCLE");
    }

    /* Pointer indirection breaks cycle: struct Node { next: Option<NonNull<Node>>, val: u64 } */
    {
        MbAbiTypeId node_id = mb_abi_declare_type(&ctx64, "Node");
        MbAbiTypeId nn_node = mb_abi_add_nonnull(&ctx64, false);
        MbAbiTypeId opt_next = mb_abi_add_option(&ctx64, nn_node);
        MbAbiFieldDef f[2] = {
            { "next", opt_next },
            { "val", u64_64 }
        };
        CHECK(mb_abi_define_struct(&ctx64, node_id, mb_repr_c(), f, 2u) == MB_LAY_OK,
              "def Node");
        CHECK(mb_layout_compute(&ctx64, node_id, &lay) == MB_LAY_OK,
              "pointer indirection breaks cycle");
        CHECK_EQ_U64(lay->size, 16, "Node size == 16");
        CHECK_EQ_U64(lay->align, 8, "Node align == 8");
    }

    /* Forward-declared but never defined -> INCOMPLETE_TYPE */
    {
        MbAbiTypeId fwd = mb_abi_declare_type(&ctx64, "ForwardOnly");
        CHECK(mb_layout_compute(&ctx64, fwd, &lay) == MB_LAY_ERR_INCOMPLETE_TYPE,
              "undefined forward decl -> INCOMPLETE_TYPE");
    }

    mb_abi_ctx_destroy(&ctx64);
    mb_abi_ctx_destroy(&ctx32);
}

int main(void) {
    test_primitives_and_pointers();
    test_structs_unions_and_live_c99();
    test_enums_and_niches();
    test_offset_of_transmute_and_c99_asserts();
    test_overflow_and_cycle_guards();

    if (g_checks_failed != 0) {
        (void)fprintf(stderr, "FAILED: %d / %d checks failed\n",
                      g_checks_failed, g_checks_run);
        return 1;
    }
    (void)printf("PASS: %d / %d ABI layout checks passed (0 failures)\n",
                 g_checks_run, g_checks_run);
    return 0;
}
