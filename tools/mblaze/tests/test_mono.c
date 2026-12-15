#include "mono.h"

#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint32_t g_tests_run = 0u;
static uint32_t g_assertions = 0u;

#define CHECK(cond) do {                                                      \
    g_assertions += 1u;                                                       \
    if (!(cond)) {                                                            \
        (void)fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #cond); \
        exit(1);                                                              \
    }                                                                         \
} while (0)

#define RUN_TEST(fn) do {                                                     \
    (void)printf("  [RUN ] %s\n", #fn);                                       \
    fn();                                                                     \
    g_tests_run += 1u;                                                        \
    (void)printf("  [PASS] %s\n", #fn);                                       \
} while (0)

static bool str_contains(const char *haystack, const char *needle) {
    return (haystack != NULL) && (needle != NULL) && (strstr(haystack, needle) != NULL);
}

static size_t str_pos(const char *haystack, const char *needle) {
    const char *p = strstr(haystack, needle);
    CHECK(p != NULL);
    return (size_t)(p - haystack);
}

/* =========================================================================
 * Test 1: Mangling, C99 validity & collision-freedom
 * ========================================================================= */

static void test_mangling_and_collision_freedom(void) {
    MbMonoCtx *ctx = mb_mono_ctx_new();
    MbMonoBuf buf;
    MbMonoTypeId ty_u8;
    MbMonoTypeId ty_u32;
    MbMonoTypeId ty_u64;
    MbMonoTypeId ty_ptr_u8;
    MbMonoTypeId ty_ptrmut_u8;
    MbMonoTypeId ty_inner1;
    MbMonoTypeId ty_inner2;
    MbMonoGenericArg args1[1];
    MbMonoGenericArg args2[2];

    CHECK(ctx != NULL);
    mb_mono_buf_init(&buf);
    CHECK(mb_mono_buf_push_cstr(&buf, NULL));
    CHECK(strcmp(mb_mono_buf_cstr(&buf), "") == 0);
    CHECK(!mb_mono_buf_push_mem(&buf, NULL, 1u));
    CHECK(mb_mono_buf_push_cstr(&buf, "0123456789012345678901234567890123456789"));
    CHECK(mb_mono_buf_push_cstr(&buf, mb_mono_buf_cstr(&buf) + 10));
    CHECK(buf.len == 70u && memcmp(buf.data + 40, buf.data + 10, 30u) == 0);

    ty_u8 = mb_mono_ty_prim(ctx, MB_MPRIM_U8);
    ty_u32 = mb_mono_ty_prim(ctx, MB_MPRIM_U32);
    ty_u64 = mb_mono_ty_prim(ctx, MB_MPRIM_U64);
    ty_ptr_u8 = mb_mono_ty_ptr(ctx, false, ty_u8);
    ty_ptrmut_u8 = mb_mono_ty_ptr(ctx, true, ty_u8);

    /* Hash-consing guarantees identical types share identical IDs */
    CHECK(ty_u32 == mb_mono_ty_prim(ctx, MB_MPRIM_U32));
    CHECK(ty_ptr_u8 == mb_mono_ty_ptr(ctx, false, ty_u8));
    CHECK(ty_ptr_u8 != ty_ptrmut_u8);

    /* blaze_mem__Vec__u32 */
    args1[0] = mb_mono_garg_type(ty_u32);
    mb_mono_buf_clear(&buf);
    CHECK(mb_mono_mangle_adt(ctx, "blaze_mem", "Vec", args1, 1u, &buf));
    CHECK(strcmp(mb_mono_buf_cstr(&buf), "blaze_mem__Vec__u32") == 0);
    CHECK(mb_mono_is_valid_c99_ident(mb_mono_buf_cstr(&buf)));

    /* blaze_own__ArrayVec__u64__c16 */
    args2[0] = mb_mono_garg_type(ty_u64);
    args2[1] = mb_mono_garg_const(16);
    mb_mono_buf_clear(&buf);
    CHECK(mb_mono_mangle_adt(ctx, "blaze_own", "ArrayVec", args2, 2u, &buf));
    CHECK(strcmp(mb_mono_buf_cstr(&buf), "blaze_own__ArrayVec__u64__c16") == 0);
    CHECK(mb_mono_is_valid_c99_ident(mb_mono_buf_cstr(&buf)));

    /* Option__ptr_u8 and Option__ptrmut_u8 */
    args1[0] = mb_mono_garg_type(ty_ptr_u8);
    mb_mono_buf_clear(&buf);
    CHECK(mb_mono_mangle_adt(ctx, "", "Option", args1, 1u, &buf));
    CHECK(strcmp(mb_mono_buf_cstr(&buf), "Option__ptr_u8") == 0);
    CHECK(mb_mono_is_valid_c99_ident(mb_mono_buf_cstr(&buf)));

    args1[0] = mb_mono_garg_type(ty_ptrmut_u8);
    mb_mono_buf_clear(&buf);
    CHECK(mb_mono_mangle_adt(ctx, "", "Option", args1, 1u, &buf));
    CHECK(strcmp(mb_mono_buf_cstr(&buf), "Option__ptrmut_u8") == 0);
    CHECK(mb_mono_is_valid_c99_ident(mb_mono_buf_cstr(&buf)));

    /* Method instantiation: Vec__u32__push */
    args1[0] = mb_mono_garg_type(ty_u32);
    mb_mono_buf_clear(&buf);
    CHECK(mb_mono_mangle_fn(ctx, "", "Vec", args1, 1u, "push", NULL, 0u, &buf));
    CHECK(strcmp(mb_mono_buf_cstr(&buf), "Vec__u32__push") == 0);
    CHECK(mb_mono_is_valid_c99_ident(mb_mono_buf_cstr(&buf)));

    /* Negative const arg including INT64_MIN (zero signed-overflow UB) */
    args1[0] = mb_mono_garg_const(INT64_MIN);
    mb_mono_buf_clear(&buf);
    CHECK(mb_mono_mangle_adt(ctx, "", "Shift", args1, 1u, &buf));
    CHECK(strcmp(mb_mono_buf_cstr(&buf), "Shift__cn9223372036854775808") == 0);
    CHECK(mb_mono_is_valid_c99_ident(mb_mono_buf_cstr(&buf)));

    /* Collision-freedom: Outer<Inner<u32>, u64> vs Outer<Inner<u32, u64>> */
    args1[0] = mb_mono_garg_type(ty_u32);
    ty_inner1 = mb_mono_ty_adt(ctx, "", "Inner", args1, 1u);
    args2[0] = mb_mono_garg_type(ty_u32);
    args2[1] = mb_mono_garg_type(ty_u64);
    ty_inner2 = mb_mono_ty_adt(ctx, "", "Inner", args2, 2u);

    {
        MbMonoBuf b1;
        MbMonoBuf b2;
        MbMonoGenericArg oa1[2];
        MbMonoGenericArg oa2[1];
        mb_mono_buf_init(&b1);
        mb_mono_buf_init(&b2);
        oa1[0] = mb_mono_garg_type(ty_inner1);
        oa1[1] = mb_mono_garg_type(ty_u64);
        oa2[0] = mb_mono_garg_type(ty_inner2);
        CHECK(mb_mono_mangle_adt(ctx, "", "Outer", oa1, 2u, &b1));
        CHECK(mb_mono_mangle_adt(ctx, "", "Outer", oa2, 1u, &b2));
        CHECK(strcmp(mb_mono_buf_cstr(&b1), mb_mono_buf_cstr(&b2)) != 0);
        CHECK(mb_mono_is_valid_c99_ident(mb_mono_buf_cstr(&b1)));
        CHECK(mb_mono_is_valid_c99_ident(mb_mono_buf_cstr(&b2)));
        mb_mono_buf_free(&b1);
        mb_mono_buf_free(&b2);
    }

    /* C99 keyword sanitization */
    mb_mono_buf_clear(&buf);
    CHECK(mb_mono_mangle_adt(ctx, "", "struct", NULL, 0u, &buf));
    CHECK(strcmp(mb_mono_buf_cstr(&buf), "mb_struct") == 0);
    CHECK(mb_mono_is_valid_c99_ident(mb_mono_buf_cstr(&buf)));

    /* Explicit collision guard: literal struct `Vec__u32` vs generic `Vec<u32>` */
    {
        MbMonoGenericParam gp_t = { "T", false };
        MbMonoFieldDef f_val = { "v", ty_u32 };
        MbMonoFieldDef f_t = { "v", mb_mono_ty_param(ctx, "T") };
        MbMonoStructDef lit_def = { "", "Vec__u32", NULL, 0u, &f_val, 1u, 0u };
        MbMonoStructDef gen_def = { "", "Vec", &gp_t, 1u, &f_t, 1u, 0u };
        MbMonoInstId id_lit = MB_MONO_INST_NONE;
        MbMonoInstId id_gen = MB_MONO_INST_NONE;
        MbMonoGenericArg ga = mb_mono_garg_type(ty_u32);

        CHECK(mb_mono_register_struct(ctx, &lit_def) == MB_MONO_OK);
        CHECK(mb_mono_register_struct(ctx, &gen_def) == MB_MONO_OK);
        CHECK(mb_mono_request_struct(ctx, "", "Vec__u32", NULL, 0u, &id_lit) == MB_MONO_OK);
        CHECK(mb_mono_request_struct(ctx, "", "Vec", &ga, 1u, &id_gen) == MB_MONO_OK);
        CHECK(id_lit != id_gen);
        CHECK(strcmp(mb_mono_get_inst(ctx, id_lit)->c_symbol,
                     mb_mono_get_inst(ctx, id_gen)->c_symbol) != 0);
        CHECK(mb_mono_is_valid_c99_ident(mb_mono_get_inst(ctx, id_lit)->c_symbol));
        CHECK(mb_mono_is_valid_c99_ident(mb_mono_get_inst(ctx, id_gen)->c_symbol));
    }

    mb_mono_buf_free(&buf);
    mb_mono_ctx_free(ctx);
}

/* =========================================================================
 * Test 2: Nested generics `Vec<Option<Pair<u32, u64>>>` + topological layout
 * ========================================================================= */

static void test_nested_vec_option_pair(void) {
    MbMonoCtx *ctx = mb_mono_ctx_new();
    MbMonoTypeId ty_u32;
    MbMonoTypeId ty_u64;
    MbMonoTypeId ty_usize;
    MbMonoTypeId ty_bool;
    MbMonoTypeId ty_A;
    MbMonoTypeId ty_B;
    MbMonoTypeId ty_T;
    MbMonoInstId id_vec = MB_MONO_INST_NONE;
    MbMonoInstId id_vec_dup = MB_MONO_INST_NONE;
    MbMonoInstId id_slot = MB_MONO_INST_NONE;
    const MbMonoInst *inst_vec;
    const MbMonoInst *inst_opt;
    const MbMonoInst *inst_pair;
    const MbMonoInst *inst_slot;
    MbMonoBuf c99;

    CHECK(ctx != NULL);
    ty_u32 = mb_mono_ty_prim(ctx, MB_MPRIM_U32);
    ty_u64 = mb_mono_ty_prim(ctx, MB_MPRIM_U64);
    ty_usize = mb_mono_ty_prim(ctx, MB_MPRIM_USIZE);
    ty_bool = mb_mono_ty_prim(ctx, MB_MPRIM_BOOL);
    ty_A = mb_mono_ty_param(ctx, "A");
    ty_B = mb_mono_ty_param(ctx, "B");
    ty_T = mb_mono_ty_param(ctx, "T");

    /* struct Pair<A, B> { first: A, second: B } */
    {
        MbMonoGenericParam gp[2] = { { "A", false }, { "B", false } };
        MbMonoFieldDef fields[2] = { { "first", ty_A }, { "second", ty_B } };
        MbMonoStructDef def = { "", "Pair", gp, 2u, fields, 2u, 0u };
        CHECK(mb_mono_register_struct(ctx, &def) == MB_MONO_OK);
    }

    /* enum Option<T> { None = 0, Some(val: T) = 1 } */
    {
        MbMonoGenericParam gp[1] = { { "T", false } };
        MbMonoFieldDef some_fields[1] = { { "val", ty_T } };
        MbMonoVariantDef vars[2] = {
            { "None", 0u, NULL, 0u },
            { "Some", 1u, some_fields, 1u }
        };
        MbMonoEnumDef def = { "", "Option", gp, 1u, vars, 2u };
        CHECK(mb_mono_register_enum(ctx, &def) == MB_MONO_OK);
    }

    /* struct Vec<T> { ptr: *mut T, len: usize, cap: usize } */
    {
        MbMonoGenericParam gp[1] = { { "T", false } };
        MbMonoFieldDef fields[3] = {
            { "ptr", mb_mono_ty_ptr(ctx, true, ty_T) },
            { "len", ty_usize },
            { "cap", ty_usize }
        };
        MbMonoStructDef def = { "", "Vec", gp, 1u, fields, 3u, 0u };
        CHECK(mb_mono_register_struct(ctx, &def) == MB_MONO_OK);
    }

    /* struct Slot<T> { item: Option<T>, active: bool } (value-embedded Option<T>) */
    {
        MbMonoGenericParam gp[1] = { { "T", false } };
        MbMonoGenericArg opt_t_arg = mb_mono_garg_type(ty_T);
        MbMonoTypeId ty_opt_t = mb_mono_ty_adt(ctx, "", "Option", &opt_t_arg, 1u);
        MbMonoFieldDef fields[2] = {
            { "item", ty_opt_t },
            { "active", ty_bool }
        };
        MbMonoStructDef def = { "", "Slot", gp, 1u, fields, 2u, 0u };
        CHECK(mb_mono_register_struct(ctx, &def) == MB_MONO_OK);
    }

    /* Request Vec<Option<Pair<u32, u64>>> */
    {
        MbMonoGenericArg pair_args[2] = { mb_mono_garg_type(ty_u32), mb_mono_garg_type(ty_u64) };
        MbMonoTypeId ty_pair = mb_mono_ty_adt(ctx, "", "Pair", pair_args, 2u);
        MbMonoGenericArg opt_arg = mb_mono_garg_type(ty_pair);
        MbMonoTypeId ty_opt = mb_mono_ty_adt(ctx, "", "Option", &opt_arg, 1u);
        MbMonoGenericArg vec_arg = mb_mono_garg_type(ty_opt);
        MbMonoGenericArg slot_arg = mb_mono_garg_type(ty_pair);

        CHECK(mb_mono_request_struct(ctx, "", "Vec", &vec_arg, 1u, &id_vec) == MB_MONO_OK);
        /* Deduplication check */
        CHECK(mb_mono_request_struct(ctx, "", "Vec", &vec_arg, 1u, &id_vec_dup) == MB_MONO_OK);
        CHECK(id_vec == id_vec_dup);
        /* Also request value-embedded Slot<Pair<u32, u64>> */
        CHECK(mb_mono_request_struct(ctx, "", "Slot", &slot_arg, 1u, &id_slot) == MB_MONO_OK);
    }

    CHECK(mb_mono_run_worklist(ctx) == MB_MONO_OK);
    /* Exactly 4 deduplicated ADT instantiations: Vec, Slot, Option, Pair */
    CHECK(mb_mono_inst_count(ctx) == 4u);

    inst_vec = mb_mono_find_inst_by_symbol(ctx, "Vec__Option__Pair__u32__u64");
    inst_opt = mb_mono_find_inst_by_symbol(ctx, "Option__Pair__u32__u64");
    inst_pair = mb_mono_find_inst_by_symbol(ctx, "Pair__u32__u64");
    inst_slot = mb_mono_find_inst_by_symbol(ctx, "Slot__Pair__u32__u64");
    CHECK(inst_vec != NULL);
    CHECK(inst_opt != NULL);
    CHECK(inst_pair != NULL);
    CHECK(inst_slot != NULL);

    /* Pair<u32, u64>: offset(first)=0, offset(second)=8, size=16, align=8 */
    CHECK(inst_pair->layout_computed);
    CHECK(inst_pair->layout.size == 16u);
    CHECK(inst_pair->layout.align == 8u);
    CHECK(inst_pair->fields[0].offset == 0u);
    CHECK(inst_pair->fields[1].offset == 8u);

    /* Option<Pair<u32, u64>>: tag=1B, payload_offset=8, payload_size=16, total=24, align=8 */
    CHECK(inst_opt->layout_computed);
    CHECK(inst_opt->layout.tag_size == 1u);
    CHECK(inst_opt->layout.has_payload);
    CHECK(inst_opt->layout.payload_offset == 8u);
    CHECK(inst_opt->layout.payload_size == 16u);
    CHECK(inst_opt->layout.payload_align == 8u);
    CHECK(inst_opt->layout.size == 24u);
    CHECK(inst_opt->layout.align == 8u);

    /* Vec<Option<Pair<u32, u64>>>: 3-word zero-stored-allocator layout (24B, align 8) */
    CHECK(inst_vec->layout_computed);
    CHECK(inst_vec->layout.size == 24u);
    CHECK(inst_vec->layout.align == 8u);
    CHECK(inst_vec->fields[0].offset == 0u);
    CHECK(inst_vec->fields[1].offset == 8u);
    CHECK(inst_vec->fields[2].offset == 16u);

    /* Slot<Pair<u32, u64>>: item(24B at 0) + active(1B at 24) -> padded to 32B, align 8 */
    CHECK(inst_slot->layout_computed);
    CHECK(inst_slot->layout.size == 32u);
    CHECK(inst_slot->layout.align == 8u);
    CHECK(inst_slot->fields[0].offset == 0u);
    CHECK(inst_slot->fields[1].offset == 24u);

    /* Topological order check in emitted C99: Pair before Option before Slot */
    mb_mono_buf_init(&c99);
    CHECK(mb_mono_emit_c99(ctx, &c99) == MB_MONO_OK);
    {
        const char *code = mb_mono_buf_cstr(&c99);
        size_t pos_pair = str_pos(code, "struct Pair__u32__u64 {");
        size_t pos_opt = str_pos(code, "struct Option__Pair__u32__u64 {");
        size_t pos_slot = str_pos(code, "struct Slot__Pair__u32__u64 {");
        CHECK(pos_pair < pos_opt);
        CHECK(pos_opt < pos_slot);
    }

    mb_mono_buf_free(&c99);
    mb_mono_ctx_free(ctx);
}

/* =========================================================================
 * Test 3: Const-generic `ArrayVec<u32, 16>` & `ArrayVec<u64, 16>` & edge cases
 * ========================================================================= */

static void test_const_generic_array_vec(void) {
    MbMonoCtx *ctx = mb_mono_ctx_new();
    MbMonoTypeId ty_u32;
    MbMonoTypeId ty_u64;
    MbMonoTypeId ty_usize;
    MbMonoTypeId ty_T;
    MbMonoInstId id_av32 = MB_MONO_INST_NONE;
    MbMonoInstId id_av64 = MB_MONO_INST_NONE;
    MbMonoInstId id_av0 = MB_MONO_INST_NONE;
    const MbMonoInst *av32;
    const MbMonoInst *av64;
    const MbMonoInst *av0;
    MbMonoBuf c99;

    CHECK(ctx != NULL);
    ty_u32 = mb_mono_ty_prim(ctx, MB_MPRIM_U32);
    ty_u64 = mb_mono_ty_prim(ctx, MB_MPRIM_U64);
    ty_usize = mb_mono_ty_prim(ctx, MB_MPRIM_USIZE);
    ty_T = mb_mono_ty_param(ctx, "T");

    /* blaze_own::ArrayVec<T, const N: usize> { data: [T; N], len: usize } */
    {
        MbMonoGenericParam gp[2] = { { "T", false }, { "N", true } };
        MbMonoFieldDef fields[2] = {
            { "data", mb_mono_ty_array_const_param(ctx, ty_T, "N") },
            { "len", ty_usize }
        };
        MbMonoStructDef def = { "blaze_own", "ArrayVec", gp, 2u, fields, 2u, 0u };
        CHECK(mb_mono_register_struct(ctx, &def) == MB_MONO_OK);
    }

    {
        MbMonoGenericArg a32[2] = { mb_mono_garg_type(ty_u32), mb_mono_garg_const(16) };
        MbMonoGenericArg a64[2] = { mb_mono_garg_type(ty_u64), mb_mono_garg_const(16) };
        MbMonoGenericArg a0[2] = { mb_mono_garg_type(ty_u32), mb_mono_garg_const(0) };
        CHECK(mb_mono_request_struct(ctx, "blaze_own", "ArrayVec", a32, 2u, &id_av32) == MB_MONO_OK);
        CHECK(mb_mono_request_struct(ctx, "blaze_own", "ArrayVec", a64, 2u, &id_av64) == MB_MONO_OK);
        CHECK(mb_mono_request_struct(ctx, "blaze_own", "ArrayVec", a0, 2u, &id_av0) == MB_MONO_OK);
    }

    CHECK(mb_mono_run_worklist(ctx) == MB_MONO_OK);

    av32 = mb_mono_get_inst(ctx, id_av32);
    av64 = mb_mono_get_inst(ctx, id_av64);
    av0 = mb_mono_get_inst(ctx, id_av0);
    CHECK(strcmp(av32->c_symbol, "blaze_own__ArrayVec__u32__c16") == 0);
    CHECK(strcmp(av64->c_symbol, "blaze_own__ArrayVec__u64__c16") == 0);
    CHECK(strcmp(av0->c_symbol, "blaze_own__ArrayVec__u32__c0") == 0);

    /* ArrayVec<u32, 16>: [u32; 16] = 64B (align 4) + usize len (8B at offset 64) -> 72B, align 8 */
    CHECK(av32->layout.size == 72u);
    CHECK(av32->layout.align == 8u);
    CHECK(av32->fields[0].offset == 0u);
    CHECK(av32->fields[0].size == 64u);
    CHECK(av32->fields[1].offset == 64u);

    /* ArrayVec<u64, 16>: [u64; 16] = 128B (align 8) + usize len (8B at offset 128) -> 136B, align 8 */
    CHECK(av64->layout.size == 136u);
    CHECK(av64->layout.align == 8u);
    CHECK(av64->fields[0].offset == 0u);
    CHECK(av64->fields[0].size == 128u);
    CHECK(av64->fields[1].offset == 128u);

    /* ArrayVec<u32, 0>: 0B array + 8B len -> 8B, align 8, valid C99 zst field */
    CHECK(av0->layout.size == 8u);
    CHECK(av0->layout.align == 8u);

    mb_mono_buf_init(&c99);
    CHECK(mb_mono_emit_c99(ctx, &c99) == MB_MONO_OK);
    CHECK(str_contains(mb_mono_buf_cstr(&c99), "uint32_t data[16];"));
    CHECK(str_contains(mb_mono_buf_cstr(&c99), "uint64_t data[16];"));
    CHECK(str_contains(mb_mono_buf_cstr(&c99), "uint8_t data_zst;"));
    mb_mono_buf_free(&c99);

    /* Negative const array length must be rejected cleanly */
    {
        MbMonoGenericArg aneg[2] = { mb_mono_garg_type(ty_u32), mb_mono_garg_const(-4) };
        CHECK(mb_mono_request_struct(ctx, "blaze_own", "ArrayVec", aneg, 2u, NULL) == MB_MONO_OK);
        CHECK(mb_mono_run_worklist(ctx) == MB_MONO_ERR_INVALID_ARRAY_LEN);
    }

    mb_mono_ctx_free(ctx);
}

/* =========================================================================
 * Test 4: Pointer/Slice indirection cycles ALLOWED vs Value cycles REJECTED
 * ========================================================================= */

static void test_recursive_pointer_vs_value_cycles(void) {
    /* Part A: Allowed pointer & slice indirection cycles + finite self-nesting */
    {
        MbMonoCtx *ctx = mb_mono_ctx_new();
        MbMonoTypeId ty_u32 = mb_mono_ty_prim(ctx, MB_MPRIM_U32);
        MbMonoTypeId ty_T = mb_mono_ty_param(ctx, "T");
        MbMonoGenericParam gp_t = { "T", false };
        MbMonoGenericArg arg_t = mb_mono_garg_type(ty_T);
        MbMonoTypeId ty_node_t = mb_mono_ty_adt(ctx, "", "Node", &arg_t, 1u);
        MbMonoTypeId ty_tree_t = mb_mono_ty_adt(ctx, "", "TreeNode", &arg_t, 1u);
        MbMonoFieldDef node_fields[2] = {
            { "val", ty_T },
            { "next", mb_mono_ty_ptr(ctx, true, ty_node_t) }
        };
        MbMonoFieldDef tree_fields[2] = {
            { "val", ty_T },
            { "children", mb_mono_ty_slice(ctx, false, ty_tree_t) }
        };
        MbMonoStructDef node_def = { "", "Node", &gp_t, 1u, node_fields, 2u, 0u };
        MbMonoStructDef tree_def = { "", "TreeNode", &gp_t, 1u, tree_fields, 2u, 0u };
        MbMonoFieldDef some_f = { "val", ty_T };
        MbMonoVariantDef opt_vars[2] = {
            { "None", 0u, NULL, 0u },
            { "Some", 1u, &some_f, 1u }
        };
        MbMonoEnumDef opt_def = { "", "Option", &gp_t, 1u, opt_vars, 2u };
        MbMonoInstId id_node = MB_MONO_INST_NONE;
        MbMonoInstId id_tree = MB_MONO_INST_NONE;
        MbMonoInstId id_opt_opt = MB_MONO_INST_NONE;
        MbMonoBuf c99;

        CHECK(mb_mono_register_struct(ctx, &node_def) == MB_MONO_OK);
        CHECK(mb_mono_register_struct(ctx, &tree_def) == MB_MONO_OK);
        CHECK(mb_mono_register_enum(ctx, &opt_def) == MB_MONO_OK);

        {
            MbMonoGenericArg a_u32 = mb_mono_garg_type(ty_u32);
            MbMonoTypeId ty_opt_u32 = mb_mono_ty_adt(ctx, "", "Option", &a_u32, 1u);
            MbMonoGenericArg a_opt_u32 = mb_mono_garg_type(ty_opt_u32);

            CHECK(mb_mono_request_struct(ctx, "", "Node", &a_u32, 1u, &id_node) == MB_MONO_OK);
            CHECK(mb_mono_request_struct(ctx, "", "TreeNode", &a_u32, 1u, &id_tree) == MB_MONO_OK);
            CHECK(mb_mono_request_enum(ctx, "", "Option", &a_opt_u32, 1u, &id_opt_opt) == MB_MONO_OK);
        }

        CHECK(mb_mono_run_worklist(ctx) == MB_MONO_OK);

        /* Node<u32>: val(4B at 0) + next(*mut Node<u32>, 8B at 8) -> 16B, align 8 */
        CHECK(mb_mono_get_inst(ctx, id_node)->layout.size == 16u);
        CHECK(mb_mono_get_inst(ctx, id_node)->layout.align == 8u);
        CHECK(mb_mono_get_inst(ctx, id_node)->fields[1].offset == 8u);

        /* TreeNode<u32>: val(4B at 0) + children(&[TreeNode<u32>], 16B at 8) -> 24B, align 8 */
        CHECK(mb_mono_get_inst(ctx, id_tree)->layout.size == 24u);
        CHECK(mb_mono_get_inst(ctx, id_tree)->layout.align == 8u);

        /* Finite nested Option<Option<u32>> succeeds cleanly: Option<u32>=8B -> Option<Option<u32>>=12B (align 4) */
        CHECK(mb_mono_get_inst(ctx, id_opt_opt)->layout.size == 12u);
        CHECK(mb_mono_get_inst(ctx, id_opt_opt)->layout.align == 4u);

        mb_mono_buf_init(&c99);
        CHECK(mb_mono_emit_c99(ctx, &c99) == MB_MONO_OK);
        CHECK(str_contains(mb_mono_buf_cstr(&c99), "typedef struct Node__u32 Node__u32;"));
        CHECK(str_contains(mb_mono_buf_cstr(&c99), "Node__u32* next;"));
        CHECK(str_contains(mb_mono_buf_cstr(&c99), "MbSliceConst_TreeNode__u32 children;"));
        /* Uninstantiated generic template slice &[TreeNode<T>] must NEVER be emitted! */
        CHECK(!str_contains(mb_mono_buf_cstr(&c99), "MbSliceConst_TreeNode__T"));
        CHECK(!str_contains(mb_mono_buf_cstr(&c99), "MbSliceConst_T "));
        mb_mono_buf_free(&c99);
        mb_mono_ctx_free(ctx);
    }

    /* Part B: Direct value-type cycle `struct DirectBad<T> { x: DirectBad<T> }` REJECTED */
    {
        MbMonoCtx *ctx = mb_mono_ctx_new();
        MbMonoTypeId ty_u32 = mb_mono_ty_prim(ctx, MB_MPRIM_U32);
        MbMonoTypeId ty_T = mb_mono_ty_param(ctx, "T");
        MbMonoGenericParam gp_t = { "T", false };
        MbMonoGenericArg arg_t = mb_mono_garg_type(ty_T);
        MbMonoTypeId ty_self = mb_mono_ty_adt(ctx, "", "DirectBad", &arg_t, 1u);
        MbMonoFieldDef f = { "x", ty_self };
        MbMonoStructDef def = { "", "DirectBad", &gp_t, 1u, &f, 1u, 0u };
        MbMonoGenericArg a_u32 = mb_mono_garg_type(ty_u32);

        CHECK(mb_mono_register_struct(ctx, &def) == MB_MONO_OK);
        CHECK(mb_mono_request_struct(ctx, "", "DirectBad", &a_u32, 1u, NULL) == MB_MONO_OK);
        CHECK(mb_mono_run_worklist(ctx) == MB_MONO_ERR_INFINITE_VALUE_CYCLE);
        CHECK(str_contains(mb_mono_last_error(ctx)->message, "DirectBad"));
        mb_mono_ctx_free(ctx);
    }

    /* Part C: Polymorphic growing value cycle `struct Bad<T> { x: Bad<Box<T>> }` REJECTED */
    {
        MbMonoCtx *ctx = mb_mono_ctx_new();
        MbMonoTypeId ty_u32 = mb_mono_ty_prim(ctx, MB_MPRIM_U32);
        MbMonoTypeId ty_T = mb_mono_ty_param(ctx, "T");
        MbMonoGenericParam gp_t = { "T", false };
        MbMonoGenericArg arg_t = mb_mono_garg_type(ty_T);
        MbMonoTypeId ty_box_t = mb_mono_ty_adt(ctx, "", "Box", &arg_t, 1u);
        MbMonoGenericArg arg_box_t = mb_mono_garg_type(ty_box_t);
        MbMonoTypeId ty_bad_box_t = mb_mono_ty_adt(ctx, "", "Bad", &arg_box_t, 1u);
        MbMonoFieldDef box_f = { "ptr", mb_mono_ty_ptr(ctx, true, ty_T) };
        MbMonoStructDef box_def = { "", "Box", &gp_t, 1u, &box_f, 1u, 0u };
        MbMonoFieldDef bad_f = { "x", ty_bad_box_t };
        MbMonoStructDef bad_def = { "", "Bad", &gp_t, 1u, &bad_f, 1u, 0u };
        MbMonoGenericArg a_u32 = mb_mono_garg_type(ty_u32);

        CHECK(mb_mono_register_struct(ctx, &box_def) == MB_MONO_OK);
        CHECK(mb_mono_register_struct(ctx, &bad_def) == MB_MONO_OK);
        CHECK(mb_mono_request_struct(ctx, "", "Bad", &a_u32, 1u, NULL) == MB_MONO_OK);
        CHECK(mb_mono_run_worklist(ctx) == MB_MONO_ERR_INFINITE_VALUE_CYCLE);
        CHECK(str_contains(mb_mono_last_error(ctx)->message, "Bad"));
        mb_mono_ctx_free(ctx);
    }

    /* Part D: Mutual polymorphic value cycle Ping<T> -> Pong<Box<T>> -> Ping<Box<T>> REJECTED */
    {
        MbMonoCtx *ctx = mb_mono_ctx_new();
        MbMonoTypeId ty_u32 = mb_mono_ty_prim(ctx, MB_MPRIM_U32);
        MbMonoTypeId ty_T = mb_mono_ty_param(ctx, "T");
        MbMonoGenericParam gp_t = { "T", false };
        MbMonoGenericArg arg_t = mb_mono_garg_type(ty_T);
        MbMonoTypeId ty_box_t = mb_mono_ty_adt(ctx, "", "Box", &arg_t, 1u);
        MbMonoGenericArg arg_box_t = mb_mono_garg_type(ty_box_t);
        MbMonoFieldDef box_f = { "ptr", mb_mono_ty_ptr(ctx, true, ty_T) };
        MbMonoStructDef box_def = { "", "Box", &gp_t, 1u, &box_f, 1u, 0u };
        MbMonoFieldDef ping_f = { "b", mb_mono_ty_adt(ctx, "", "Pong", &arg_box_t, 1u) };
        MbMonoStructDef ping_def = { "", "Ping", &gp_t, 1u, &ping_f, 1u, 0u };
        MbMonoFieldDef pong_f = { "a", mb_mono_ty_adt(ctx, "", "Ping", &arg_t, 1u) };
        MbMonoStructDef pong_def = { "", "Pong", &gp_t, 1u, &pong_f, 1u, 0u };
        MbMonoGenericArg a_u32 = mb_mono_garg_type(ty_u32);

        CHECK(mb_mono_register_struct(ctx, &box_def) == MB_MONO_OK);
        CHECK(mb_mono_register_struct(ctx, &ping_def) == MB_MONO_OK);
        CHECK(mb_mono_register_struct(ctx, &pong_def) == MB_MONO_OK);
        CHECK(mb_mono_request_struct(ctx, "", "Ping", &a_u32, 1u, NULL) == MB_MONO_OK);
        CHECK(mb_mono_run_worklist(ctx) == MB_MONO_ERR_INFINITE_VALUE_CYCLE);
        mb_mono_ctx_free(ctx);
    }

    /* Part E: Infinite polymorphic function recursion terminated cleanly by inst limit */
    {
        MbMonoCtx *ctx = mb_mono_ctx_new();
        MbMonoTypeId ty_u32 = mb_mono_ty_prim(ctx, MB_MPRIM_U32);
        MbMonoTypeId ty_T = mb_mono_ty_param(ctx, "T");
        MbMonoGenericParam gp_t = { "T", false };
        MbMonoGenericArg arg_t = mb_mono_garg_type(ty_T);
        MbMonoTypeId ty_box_t = mb_mono_ty_adt(ctx, "", "Box", &arg_t, 1u);
        MbMonoFieldDef box_f = { "ptr", mb_mono_ty_ptr(ctx, true, ty_T) };
        MbMonoStructDef box_def = { "", "Box", &gp_t, 1u, &box_f, 1u, 0u };
        MbMonoGenericArg call_arg = mb_mono_garg_type(ty_box_t);
        MbMonoBodyOp op;
        MbMonoFnDef boom_def;
        MbMonoGenericArg a_u32 = mb_mono_garg_type(ty_u32);

        mb_mono_ctx_set_limits(ctx, 32u, 16u);
        CHECK(mb_mono_register_struct(ctx, &box_def) == MB_MONO_OK);
        memset(&op, 0, sizeof(op));
        op.kind = MB_BOP_CALL;
        op.callee_name = "boom";
        op.callee_args = &call_arg;
        op.callee_arg_count = 1u;
        memset(&boom_def, 0, sizeof(boom_def));
        boom_def.name = "boom";
        boom_def.fn_generics = &gp_t;
        boom_def.fn_generic_count = 1u;
        boom_def.ret_ty = mb_mono_ty_prim(ctx, MB_MPRIM_UNIT);
        boom_def.body_ops = &op;
        boom_def.body_op_count = 1u;

        CHECK(mb_mono_register_fn(ctx, &boom_def) == MB_MONO_OK);
        CHECK(mb_mono_request_fn(ctx, "", "", "boom", NULL, 1u, NULL) == MB_MONO_ERR_INVALID_ARG);
        CHECK(mb_mono_request_fn(ctx, "", "", "boom", &a_u32, 1u, NULL) == MB_MONO_OK);
        CHECK(mb_mono_run_worklist(ctx) == MB_MONO_ERR_INST_LIMIT);
        mb_mono_ctx_free(ctx);
    }
}

/* =========================================================================
 * Test 5: `using` capability desugaring, multi-hop forwarding, nested `with`
 *         shadowing, and missing-capability / type-mismatch error detection
 * ========================================================================= */

static void test_using_capabilities_and_with_shadowing(void) {
    /* Part A: Standalone MbCapScopeStack tests */
    {
        MbCapScopeStack st;
        MbCapBinding b;
        bool mismatch = false;
        mb_cap_stack_init(&st);
        CHECK(mb_cap_stack_pop_scope(&st) == MB_MONO_ERR_SCOPE_UNDERFLOW);
        mb_cap_stack_push_scope(&st);
        CHECK(mb_cap_stack_bind(&st, "alloc", "Alloc<'_>", "arena_outer", true));
        CHECK(mb_cap_stack_resolve(&st, "alloc", "Alloc", &b, &mismatch));
        CHECK(!mismatch);
        CHECK(strcmp(b.c_expr, "arena_outer") == 0);
        CHECK(b.take_addr);

        /* Shadow in inner scope */
        mb_cap_stack_push_scope(&st);
        CHECK(mb_cap_stack_bind(&st, "alloc", "Alloc<'_>", "arena_inner_ptr", false));
        CHECK(mb_cap_stack_resolve(&st, "alloc", "Alloc<'_>", &b, &mismatch));
        CHECK(strcmp(b.c_expr, "arena_inner_ptr") == 0);
        CHECK(!b.take_addr);

        /* Pop inner scope -> outer restored */
        CHECK(mb_cap_stack_pop_scope(&st) == MB_MONO_OK);
        CHECK(mb_cap_stack_resolve(&st, "alloc", "Alloc", &b, &mismatch));
        CHECK(strcmp(b.c_expr, "arena_outer") == 0);
        CHECK(b.take_addr);

        /* Type mismatch detection */
        CHECK(!mb_cap_stack_resolve(&st, "alloc", "Clock", &b, &mismatch));
        CHECK(mismatch);

        /* Missing capability */
        CHECK(!mb_cap_stack_resolve(&st, "clock", "Clock", &b, &mismatch));
        CHECK(!mismatch);

        CHECK(mb_cap_stack_bind(&st, "pool", "&'a mut own::Pool<'a, data::Row<u8>>", "rows", false));
        CHECK(mb_cap_stack_resolve(&st, "pool", "Pool<data::Row<u8>>", &b, &mismatch));
        CHECK(!mb_cap_stack_resolve(&st, "pool", "Pool<data::Row<u64>>", &b, &mismatch));
        CHECK(mismatch);
        CHECK(!mb_cap_stack_resolve(&st, "pool", "Row<u8>", &b, &mismatch));
        CHECK(mismatch);
        {
            MbMonoBuf left, right;
            mb_mono_buf_init(&left);
            mb_mono_buf_init(&right);
            CHECK(mb_mono_cap_c_type("Pool<A, B>", NULL, &left));
            CHECK(mb_mono_cap_c_type("Pool<AB>", NULL, &right));
            CHECK(strcmp(mb_mono_buf_cstr(&left), mb_mono_buf_cstr(&right)) != 0);
            mb_mono_buf_free(&left);
            mb_mono_buf_free(&right);
        }

        mb_cap_stack_free(&st);
    }

    /* Part B: Full multi-hop `using alloc` + `clock` + nested `with` shadowing */
    {
        MbMonoCtx *ctx = mb_mono_ctx_new();
        MbMonoTypeId ty_u32 = mb_mono_ty_prim(ctx, MB_MPRIM_U32);
        MbMonoTypeId ty_usize = mb_mono_ty_prim(ctx, MB_MPRIM_USIZE);
        MbMonoTypeId ty_unit = mb_mono_ty_prim(ctx, MB_MPRIM_UNIT);
        MbMonoTypeId ty_T = mb_mono_ty_param(ctx, "T");
        MbMonoGenericParam gp_t = { "T", false };
        MbMonoCapParam cap_alloc = { "alloc", "Alloc<'_>", NULL, false };
        MbMonoCapParam cap_both[2] = {
            { "alloc", "Alloc<'_>", NULL, false },
            { "clock", "Clock", NULL, false }
        };
        MbMonoInstId id_top = MB_MONO_INST_NONE;
        MbMonoInstId id_mid = MB_MONO_INST_NONE;
        MbMonoInstId id_foo = MB_MONO_INST_NONE;
        MbMonoBuf c99;

        /* struct Vec<T> { ptr: *mut T, len: usize, cap: usize } */
        {
            MbMonoFieldDef fields[3] = {
                { "ptr", mb_mono_ty_ptr(ctx, true, ty_T) },
                { "len", ty_usize },
                { "cap", ty_usize }
            };
            MbMonoStructDef def = { "", "Vec", &gp_t, 1u, fields, 3u, 0u };
            CHECK(mb_mono_register_struct(ctx, &def) == MB_MONO_OK);
        }

        /* fn Vec<T>::push(&mut self, val: T) using alloc: Alloc<'_> */
        {
            MbMonoParamDef p = { "val", ty_T };
            MbMonoFnDef def;
            memset(&def, 0, sizeof(def));
            def.owner_type = "Vec";
            def.name = "push";
            def.owner_generics = &gp_t;
            def.owner_generic_count = 1u;
            def.self_kind = MB_MSELF_REF_MUT;
            def.self_ty = MB_MONO_TYPE_NONE;
            def.params = &p;
            def.param_count = 1u;
            def.ret_ty = ty_unit;
            def.using_caps = &cap_alloc;
            def.using_cap_count = 1u;
            CHECK(mb_mono_register_fn(ctx, &def) == MB_MONO_OK);
        }

        /* fn foo(a: u32) -> u32 using alloc: Alloc<'_>, clock: Clock */
        {
            MbMonoParamDef p = { "a", ty_u32 };
            MbMonoFnDef def;
            memset(&def, 0, sizeof(def));
            def.name = "foo";
            def.params = &p;
            def.param_count = 1u;
            def.ret_ty = ty_u32;
            def.using_caps = cap_both;
            def.using_cap_count = 2u;
            CHECK(mb_mono_register_fn(ctx, &def) == MB_MONO_OK);
        }

        /* fn mid_push<T>(v: &mut Vec<T>, x: T) using alloc: Alloc<'_> { Vec<T>::push(v, x) } */
        {
            MbMonoGenericArg arg_t = mb_mono_garg_type(ty_T);
            MbMonoTypeId ty_vec_t = mb_mono_ty_adt(ctx, "", "Vec", &arg_t, 1u);
            MbMonoParamDef params[2] = {
                { "v", mb_mono_ty_ref(ctx, true, ty_vec_t) },
                { "x", ty_T }
            };
            MbMonoBodyOp op;
            MbMonoFnDef def;
            memset(&op, 0, sizeof(op));
            op.kind = MB_BOP_CALL;
            op.callee_owner = "Vec";
            op.callee_name = "push";
            op.callee_args = &arg_t;
            op.callee_arg_count = 1u;
            op.call_args_c = "v, x";

            memset(&def, 0, sizeof(def));
            def.name = "mid_push";
            def.fn_generics = &gp_t;
            def.fn_generic_count = 1u;
            def.params = params;
            def.param_count = 2u;
            def.ret_ty = ty_unit;
            def.using_caps = &cap_alloc;
            def.using_cap_count = 1u;
            def.body_ops = &op;
            def.body_op_count = 1u;
            CHECK(mb_mono_register_fn(ctx, &def) == MB_MONO_OK);
        }

        /*
         * fn top_driver() {
         *   with alloc = outer_arena {           // take_addr = true  -> &outer_arena
         *     mid_push::<u32>(&v, 1u);           // call 0: &outer_arena
         *     with alloc = inner_bump_ptr {      // take_addr = false -> inner_bump_ptr
         *       mid_push::<u32>(&v, 2u);         // call 1: inner_bump_ptr (shadowed!)
         *       with clock = sys_clock {         // take_addr = true  -> &sys_clock
         *         foo(42u);                      // call 2: inner_bump_ptr, &sys_clock
         *       }
         *     }
         *     mid_push::<u32>(&v, 3u);           // call 3: &outer_arena (restored!)
         *   }
         * }
         */
        {
            MbMonoGenericArg arg_u32 = mb_mono_garg_type(ty_u32);
            MbMonoBodyOp ops[10];
            MbMonoFnDef def;
            memset(ops, 0, sizeof(ops));

            ops[0].kind = MB_BOP_WITH_BEGIN;
            ops[0].cap_name = "alloc";
            ops[0].cap_type = "Alloc<'_>";
            ops[0].cap_c_expr = "outer_arena";
            ops[0].cap_take_addr = true;

            ops[1].kind = MB_BOP_CALL;
            ops[1].callee_name = "mid_push";
            ops[1].callee_args = &arg_u32;
            ops[1].callee_arg_count = 1u;
            ops[1].call_args_c = "&v, 1u";

            ops[2].kind = MB_BOP_WITH_BEGIN;
            ops[2].cap_name = "alloc";
            ops[2].cap_type = "Alloc<'_>";
            ops[2].cap_c_expr = "inner_bump_ptr";
            ops[2].cap_take_addr = false;

            ops[3].kind = MB_BOP_CALL;
            ops[3].callee_name = "mid_push";
            ops[3].callee_args = &arg_u32;
            ops[3].callee_arg_count = 1u;
            ops[3].call_args_c = "&v, 2u";

            ops[4].kind = MB_BOP_WITH_BEGIN;
            ops[4].cap_name = "clock";
            ops[4].cap_type = "Clock";
            ops[4].cap_c_expr = "sys_clock";
            ops[4].cap_take_addr = true;

            ops[5].kind = MB_BOP_CALL;
            ops[5].callee_name = "foo";
            ops[5].call_args_c = "42u";

            ops[6].kind = MB_BOP_WITH_END;
            ops[7].kind = MB_BOP_WITH_END;

            ops[8].kind = MB_BOP_CALL;
            ops[8].callee_name = "mid_push";
            ops[8].callee_args = &arg_u32;
            ops[8].callee_arg_count = 1u;
            ops[8].call_args_c = "&v, 3u";

            ops[9].kind = MB_BOP_WITH_END;

            memset(&def, 0, sizeof(def));
            def.name = "top_driver";
            def.ret_ty = ty_unit;
            def.body_ops = ops;
            def.body_op_count = 10u;
            CHECK(mb_mono_register_fn(ctx, &def) == MB_MONO_OK);
        }

        CHECK(mb_mono_request_fn(ctx, "", "", "top_driver", NULL, 0u, &id_top) == MB_MONO_OK);
        CHECK(mb_mono_run_worklist(ctx) == MB_MONO_OK);

        /* Verify multi-hop transitive instantiation + lowered calls */
        {
            const MbMonoInst *top = mb_mono_get_inst(ctx, id_top);
            const MbMonoInst *mid = mb_mono_find_inst_by_symbol(ctx, "mid_push__u32");
            const MbMonoInst *push = mb_mono_find_inst_by_symbol(ctx, "Vec__u32__push");
            const MbMonoInst *foo = mb_mono_find_inst_by_symbol(ctx, "foo");
            CHECK(top != NULL && mid != NULL && push != NULL && foo != NULL);
            id_mid = mid->id;
            id_foo = foo->id;
            (void)id_mid;
            (void)id_foo;

            /* top_driver calls: outer -> inner -> (inner, sys_clock) -> outer restored */
            CHECK(top->call_count == 4u);
            CHECK(strcmp(top->calls[0].callee_c_name, "mid_push__u32") == 0);
            CHECK(top->calls[0].cap_arg_count == 1u);
            CHECK(strcmp(top->calls[0].cap_arg_exprs[0], "&outer_arena") == 0);

            CHECK(strcmp(top->calls[1].callee_c_name, "mid_push__u32") == 0);
            CHECK(top->calls[1].cap_arg_count == 1u);
            CHECK(strcmp(top->calls[1].cap_arg_exprs[0], "inner_bump_ptr") == 0);

            CHECK(strcmp(top->calls[2].callee_c_name, "foo") == 0);
            CHECK(top->calls[2].cap_arg_count == 2u);
            CHECK(strcmp(top->calls[2].cap_arg_exprs[0], "inner_bump_ptr") == 0);
            CHECK(strcmp(top->calls[2].cap_arg_exprs[1], "&sys_clock") == 0);

            CHECK(strcmp(top->calls[3].callee_c_name, "mid_push__u32") == 0);
            CHECK(top->calls[3].cap_arg_count == 1u);
            CHECK(strcmp(top->calls[3].cap_arg_exprs[0], "&outer_arena") == 0);

            /* mid_push__u32 forwards __cap_alloc to Vec__u32__push */
            CHECK(mid->call_count == 1u);
            CHECK(strcmp(mid->calls[0].callee_c_name, "Vec__u32__push") == 0);
            CHECK(mid->calls[0].cap_arg_count == 1u);
            CHECK(strcmp(mid->calls[0].cap_arg_exprs[0], "__cap_alloc") == 0);
        }

        mb_mono_buf_init(&c99);
        CHECK(mb_mono_emit_c99(ctx, &c99) == MB_MONO_OK);
        CHECK(str_contains(mb_mono_buf_cstr(&c99),
                           "uint32_t foo(uint32_t a, mblaze_alloc_t* __cap_alloc, mblaze_clock_t* __cap_clock);"));
        CHECK(str_contains(mb_mono_buf_cstr(&c99),
                           "void Vec__u32__push(Vec__u32* self, uint32_t val, mblaze_alloc_t* __cap_alloc);"));
        CHECK(str_contains(mb_mono_buf_cstr(&c99),
                           "foo(42u, inner_bump_ptr, &sys_clock);"));
        mb_mono_buf_free(&c99);
        mb_mono_ctx_free(ctx);
    }

    /* Part C: Missing ambient capability produces clear MB_MONO_ERR_MISSING_CAPABILITY */
    {
        MbMonoCtx *ctx = mb_mono_ctx_new();
        MbMonoTypeId ty_unit = mb_mono_ty_prim(ctx, MB_MPRIM_UNIT);
        MbMonoCapParam cap_alloc = { "alloc", "Alloc<'_>", NULL, false };
        MbMonoFnDef callee;
        MbMonoFnDef caller;
        MbMonoBodyOp op;

        memset(&callee, 0, sizeof(callee));
        callee.name = "needs_alloc";
        callee.ret_ty = ty_unit;
        callee.using_caps = &cap_alloc;
        callee.using_cap_count = 1u;
        CHECK(mb_mono_register_fn(ctx, &callee) == MB_MONO_OK);

        memset(&op, 0, sizeof(op));
        op.kind = MB_BOP_CALL;
        op.callee_name = "needs_alloc";

        memset(&caller, 0, sizeof(caller));
        caller.name = "orphan_caller";
        caller.ret_ty = ty_unit;
        caller.body_ops = &op;
        caller.body_op_count = 1u;
        CHECK(mb_mono_register_fn(ctx, &caller) == MB_MONO_OK);

        CHECK(mb_mono_request_fn(ctx, "", "", "orphan_caller", NULL, 0u, NULL) == MB_MONO_OK);
        CHECK(mb_mono_run_worklist(ctx) == MB_MONO_ERR_MISSING_CAPABILITY);
        CHECK(str_contains(mb_mono_last_error(ctx)->message, "alloc"));
        CHECK(str_contains(mb_mono_last_error(ctx)->message, "needs_alloc"));
        CHECK(str_contains(mb_mono_last_error(ctx)->message, "orphan_caller"));
        mb_mono_ctx_free(ctx);
    }

    /* Part D: Wrong capability type bound in `with` produces MB_MONO_ERR_CAPABILITY_TYPE_MISMATCH */
    {
        MbMonoCtx *ctx = mb_mono_ctx_new();
        MbMonoTypeId ty_unit = mb_mono_ty_prim(ctx, MB_MPRIM_UNIT);
        MbMonoCapParam cap_alloc = { "alloc", "Alloc<'_>", NULL, false };
        MbMonoFnDef callee;
        MbMonoFnDef caller;
        MbMonoBodyOp ops[3];

        memset(&callee, 0, sizeof(callee));
        callee.name = "needs_alloc";
        callee.ret_ty = ty_unit;
        callee.using_caps = &cap_alloc;
        callee.using_cap_count = 1u;
        CHECK(mb_mono_register_fn(ctx, &callee) == MB_MONO_OK);

        memset(ops, 0, sizeof(ops));
        ops[0].kind = MB_BOP_WITH_BEGIN;
        ops[0].cap_name = "alloc";
        ops[0].cap_type = "Clock";
        ops[0].cap_c_expr = "sys_clock";
        ops[0].cap_take_addr = true;
        ops[1].kind = MB_BOP_CALL;
        ops[1].callee_name = "needs_alloc";
        ops[2].kind = MB_BOP_WITH_END;

        memset(&caller, 0, sizeof(caller));
        caller.name = "bad_type_caller";
        caller.ret_ty = ty_unit;
        caller.body_ops = ops;
        caller.body_op_count = 3u;
        CHECK(mb_mono_register_fn(ctx, &caller) == MB_MONO_OK);

        CHECK(mb_mono_request_fn(ctx, "", "", "bad_type_caller", NULL, 0u, NULL) == MB_MONO_OK);
        CHECK(mb_mono_run_worklist(ctx) == MB_MONO_ERR_CAPABILITY_TYPE_MISMATCH);
        mb_mono_ctx_free(ctx);
    }
}

/* =========================================================================
 * Test 6: `dyn Alloc` fat-pointer vtable generation & live runtime dispatch
 * ========================================================================= */

/* Mirror of emitted C99 fat-pointer dispatch to prove runtime semantics end-to-end */
typedef struct TestBumpAlloc {
    uint8_t buf[64];
    size_t cursor;
    bool dropped;
} TestBumpAlloc;

typedef struct TestVtable_Alloc {
    size_t size;
    size_t align;
    void (*drop_fn)(void *data);
    uint8_t *(*alloc)(void *self, size_t size, size_t align);
    void (*dealloc)(void *self, uint8_t *ptr, size_t size, size_t align);
} TestVtable_Alloc;

typedef struct TestDyn_Alloc {
    void *data;
    const TestVtable_Alloc *vtable;
} TestDyn_Alloc;

static void test_bump_drop(TestBumpAlloc *b) { b->dropped = true; }

static uint8_t *test_bump_alloc(TestBumpAlloc *b, size_t size, size_t align) {
    size_t mask = (align > 1u) ? (align - 1u) : 0u;
    size_t off = (b->cursor + mask) & (~mask);
    if (off + size > sizeof(b->buf)) {
        return NULL;
    }
    b->cursor = off + size;
    return &b->buf[off];
}

static void test_bump_dealloc(TestBumpAlloc *b, uint8_t *ptr, size_t size, size_t align) {
    (void)b; (void)ptr; (void)size; (void)align;
}

static void test_drop_tramp_bump(void *data) { test_bump_drop((TestBumpAlloc *)data); }
static uint8_t *test_alloc_tramp_bump(void *self, size_t size, size_t align) {
    return test_bump_alloc((TestBumpAlloc *)self, size, align);
}
static void test_dealloc_tramp_bump(void *self, uint8_t *ptr, size_t size, size_t align) {
    test_bump_dealloc((TestBumpAlloc *)self, ptr, size, align);
}

static const TestVtable_Alloc g_test_vtable_bump = {
    sizeof(TestBumpAlloc),
    8u,
    test_drop_tramp_bump,
    test_alloc_tramp_bump,
    test_dealloc_tramp_bump
};

static TestDyn_Alloc test_coerce_bump(TestBumpAlloc *val) {
    TestDyn_Alloc fat;
    fat.data = (void *)val;
    fat.vtable = &g_test_vtable_bump;
    return fat;
}

static void test_dyn_alloc_vtable_generation_and_dispatch(void) {
    MbMonoCtx *ctx = mb_mono_ctx_new();
    MbMonoTypeId ty_u8 = mb_mono_ty_prim(ctx, MB_MPRIM_U8);
    MbMonoTypeId ty_usize = mb_mono_ty_prim(ctx, MB_MPRIM_USIZE);
    MbMonoTypeId ty_unit = mb_mono_ty_prim(ctx, MB_MPRIM_UNIT);
    MbMonoTypeId ty_ptr_u8 = mb_mono_ty_ptr(ctx, true, ty_u8);
    MbMonoTypeId ty_bump;
    MbMonoTypeId ty_arena;
    MbMonoInstId vt_bump_id = MB_MONO_INST_NONE;
    MbMonoInstId vt_bump_dup = MB_MONO_INST_NONE;
    MbMonoInstId vt_arena_id = MB_MONO_INST_NONE;
    MbMonoBuf c99;

    /* Concrete allocator structs: BumpAlloc & ArenaAlloc */
    {
        MbMonoFieldDef bump_fields[2] = { { "cursor", ty_usize }, { "limit", ty_usize } };
        MbMonoStructDef bump_def = { "", "BumpAlloc", NULL, 0u, bump_fields, 2u, 0u };
        MbMonoFieldDef arena_fields[3] = {
            { "head", ty_ptr_u8 }, { "used", ty_usize }, { "cap", ty_usize }
        };
        MbMonoStructDef arena_def = { "", "ArenaAlloc", NULL, 0u, arena_fields, 3u, 0u };
        CHECK(mb_mono_register_struct(ctx, &bump_def) == MB_MONO_OK);
        CHECK(mb_mono_register_struct(ctx, &arena_def) == MB_MONO_OK);
    }

    /* trait Alloc { fn alloc(&mut self, size: usize, align: usize) -> *mut u8; fn dealloc(...); } */
    {
        MbMonoParamDef alloc_params[2] = { { "size", ty_usize }, { "align", ty_usize } };
        MbMonoParamDef dealloc_params[3] = {
            { "ptr", ty_ptr_u8 }, { "size", ty_usize }, { "align", ty_usize }
        };
        MbMonoTraitMethodDef methods[2] = {
            { "alloc", MB_MSELF_REF_MUT, alloc_params, 2u, ty_ptr_u8, NULL, 0u },
            { "dealloc", MB_MSELF_REF_MUT, dealloc_params, 3u, ty_unit, NULL, 0u }
        };
        MbMonoTraitDef tr = { "Alloc", methods, 2u };
        CHECK(mb_mono_register_trait(ctx, &tr) == MB_MONO_OK);
    }

    ty_bump = mb_mono_ty_adt(ctx, "", "BumpAlloc", NULL, 0u);
    ty_arena = mb_mono_ty_adt(ctx, "", "ArenaAlloc", NULL, 0u);

    {
        MbMonoTypeId pair = mb_mono_ty_array(ctx, ty_u8, 2);
        MbMonoParamDef input = { "input", pair };
        MbMonoCapParam scale = { "scale", "Scale", "uint8_t", true };
        MbMonoTraitMethodDef method = { "pair", MB_MSELF_REF, &input, 1u, pair, &scale, 1u };
        MbMonoTraitDef trait = { "Pair", &method, 1u };
        const char *symbol = "BumpAlloc__pair";
        MbMonoDynImplDef impl = { "Pair", ty_bump, NULL, &symbol, 1u };
        MbMonoFnDef fn = {
            .owner_type = "BumpAlloc", .name = "pair", .self_kind = MB_MSELF_REF, .self_ty = ty_bump,
            .params = &input, .param_count = 1u, .ret_ty = pair, .using_caps = &scale, .using_cap_count = 1u
        };
        CHECK(mb_mono_register_fn(ctx, &fn) == MB_MONO_OK);
        CHECK(mb_mono_request_fn(ctx, "", "BumpAlloc", "pair", NULL, 0u, NULL) == MB_MONO_OK);
        CHECK(mb_mono_register_trait(ctx, &trait) == MB_MONO_OK);
        CHECK(mb_mono_register_dyn_impl(ctx, &impl) == MB_MONO_OK);
        CHECK(mb_mono_request_dyn_vtable(ctx, "Pair", ty_bump, NULL) == MB_MONO_OK);
    }

    /* Register dyn Alloc impls for BumpAlloc (with drop) & ArenaAlloc (no-op drop) */
    {
        const char *bump_methods[2] = { "BumpAlloc__alloc", "BumpAlloc__dealloc" };
        const char *arena_methods[2] = { "ArenaAlloc__alloc", "ArenaAlloc__dealloc" };
        MbMonoDynImplDef di_bump = { "Alloc", ty_bump, "BumpAlloc__drop", bump_methods, 2u };
        MbMonoDynImplDef di_arena = { "Alloc", ty_arena, NULL, arena_methods, 2u };
        CHECK(mb_mono_register_dyn_impl(ctx, &di_bump) == MB_MONO_OK);
        CHECK(mb_mono_register_dyn_impl(ctx, &di_arena) == MB_MONO_OK);
    }

    /* Trigger BumpAlloc via function body coercion op, ArenaAlloc directly */
    {
        MbMonoBodyOp op;
        MbMonoFnDef coerce_fn;
        memset(&op, 0, sizeof(op));
        op.kind = MB_BOP_COERCE_DYN;
        op.target_ty = ty_bump;
        op.trait_name = "Alloc";

        memset(&coerce_fn, 0, sizeof(coerce_fn));
        coerce_fn.name = "make_dyn_alloc";
        coerce_fn.ret_ty = mb_mono_ty_dyn(ctx, "Alloc", true);
        coerce_fn.body_ops = &op;
        coerce_fn.body_op_count = 1u;
        CHECK(mb_mono_register_fn(ctx, &coerce_fn) == MB_MONO_OK);
        CHECK(mb_mono_request_fn(ctx, "", "", "make_dyn_alloc", NULL, 0u, NULL) == MB_MONO_OK);
    }

    CHECK(mb_mono_request_dyn_vtable(ctx, "Alloc", ty_arena, &vt_arena_id) == MB_MONO_OK);
    CHECK(mb_mono_run_worklist(ctx) == MB_MONO_OK);

    /* Requesting BumpAlloc vtable again deduplicates cleanly */
    CHECK(mb_mono_request_dyn_vtable(ctx, "Alloc", ty_bump, &vt_bump_id) == MB_MONO_OK);
    CHECK(mb_mono_request_dyn_vtable(ctx, "Alloc", ty_bump, &vt_bump_dup) == MB_MONO_OK);
    CHECK(vt_bump_id == vt_bump_dup);
    CHECK(vt_bump_id != vt_arena_id);

    CHECK(mb_mono_get_inst(ctx, vt_bump_id)->layout.size == 16u);
    CHECK(mb_mono_get_inst(ctx, vt_bump_id)->layout.align == 8u);
    CHECK(mb_mono_get_inst(ctx, vt_arena_id)->layout.size == 24u);
    CHECK(mb_mono_get_inst(ctx, vt_arena_id)->layout.align == 8u);

    mb_mono_buf_init(&c99);
    CHECK(mb_mono_emit_c99(ctx, &c99) == MB_MONO_OK);
    {
        const char *code = mb_mono_buf_cstr(&c99);
        CHECK(str_contains(code, "typedef struct MbVtable_Alloc {"));
        CHECK(str_contains(code, "void BumpAlloc__pair(uint8_t (*_mb_sret)[2], const BumpAlloc* self, const uint8_t input[2], const uint8_t* __cap_scale);"));
        CHECK(str_contains(code, "void (*pair)(uint8_t (*_mb_sret)[2], void* self, const uint8_t input[2], const uint8_t* __cap_scale);"));
        CHECK(str_contains(code, "static void mb_vt_tramp_Pair__BumpAlloc__pair(uint8_t (*_mb_sret)[2], void* self, const uint8_t input[2], const uint8_t* __cap_scale)"));
        CHECK(str_contains(code, "BumpAlloc__pair(_mb_sret, (BumpAlloc*)self, input, __cap_scale);"));
        CHECK(str_contains(code, "size_t size;"));
        CHECK(str_contains(code, "size_t align;"));
        CHECK(str_contains(code, "void (*drop_fn)(void* data);"));
        CHECK(str_contains(code, "uint8_t* (*alloc)(void* self, size_t size, size_t align);"));
        CHECK(str_contains(code, "void (*dealloc)(void* self, uint8_t* ptr, size_t size, size_t align);"));
        CHECK(str_contains(code, "typedef struct MbDyn_Alloc {"));
        CHECK(str_contains(code, "void* data;"));
        CHECK(str_contains(code, "const MbVtable_Alloc* vtable;"));
        CHECK(str_contains(code, "BumpAlloc__drop((BumpAlloc*)data);"));
        CHECK(str_contains(code, "return BumpAlloc__alloc((BumpAlloc*)self, size, align);"));
        CHECK(str_contains(code, "static const MbVtable_Alloc mb_vtable_Alloc__BumpAlloc = {"));
        CHECK(str_contains(code, "static inline MbDyn_Alloc mb_coerce_BumpAlloc_to_dyn_Alloc(BumpAlloc* val)"));
        CHECK(str_contains(code, "static const MbVtable_Alloc mb_vtable_Alloc__ArenaAlloc = {"));
        CHECK(str_contains(code, "static inline MbDyn_Alloc mb_coerce_ArenaAlloc_to_dyn_Alloc(ArenaAlloc* val)"));
    }

    /* Live runtime execution of the exact fat-pointer vtable dispatch pattern */
    {
        TestBumpAlloc bump;
        TestDyn_Alloc dyn;
        uint8_t *p1;
        uint8_t *p2;
        memset(&bump, 0, sizeof(bump));
        dyn = test_coerce_bump(&bump);
        CHECK(dyn.vtable->size == sizeof(TestBumpAlloc));
        CHECK(dyn.vtable->align == 8u);
        p1 = dyn.vtable->alloc(dyn.data, 12u, 4u);
        p2 = dyn.vtable->alloc(dyn.data, 16u, 8u);
        CHECK(p1 != NULL && p2 != NULL);
        CHECK((size_t)(p2 - p1) == 16u);
        dyn.vtable->dealloc(dyn.data, p2, 16u, 8u);
        CHECK(!bump.dropped);
        dyn.vtable->drop_fn(dyn.data);
        CHECK(bump.dropped);
    }

    mb_mono_buf_free(&c99);
    mb_mono_ctx_free(ctx);
}

/* =========================================================================
 * Test 7: End-to-end determinism across repeated runs + stress resizing
 * ========================================================================= */

static void build_full_scenario(MbMonoBuf *out_c99, MbMonoBuf *out_order) {
    MbMonoCtx *ctx = mb_mono_ctx_new();
    MbMonoTypeId ty_u8 = mb_mono_ty_prim(ctx, MB_MPRIM_U8);
    MbMonoTypeId ty_u32 = mb_mono_ty_prim(ctx, MB_MPRIM_U32);
    MbMonoTypeId ty_u64 = mb_mono_ty_prim(ctx, MB_MPRIM_U64);
    MbMonoTypeId ty_usize = mb_mono_ty_prim(ctx, MB_MPRIM_USIZE);
    MbMonoTypeId ty_unit = mb_mono_ty_prim(ctx, MB_MPRIM_UNIT);
    MbMonoTypeId ty_T = mb_mono_ty_param(ctx, "T");
    MbMonoGenericParam gp_t = { "T", false };
    MbMonoGenericParam gp_tn[2] = { { "T", false }, { "N", true } };
    MbMonoCapParam cap_alloc = { "alloc", "Alloc<'_>", NULL, false };
    size_t i;

    /* Vec<T>, ArrayVec<T, N>, Node<T>, BumpAlloc, trait Alloc, fn pipeline */
    {
        MbMonoFieldDef vf[3] = {
            { "ptr", mb_mono_ty_ptr(ctx, true, ty_T) },
            { "len", ty_usize },
            { "cap", ty_usize }
        };
        MbMonoStructDef vd = { "blaze_mem", "Vec", &gp_t, 1u, vf, 3u, 0u };
        MbMonoFieldDef af[2] = {
            { "data", mb_mono_ty_array_const_param(ctx, ty_T, "N") },
            { "len", ty_usize }
        };
        MbMonoStructDef ad = { "blaze_own", "ArrayVec", gp_tn, 2u, af, 2u, 0u };
        MbMonoGenericArg at = mb_mono_garg_type(ty_T);
        MbMonoFieldDef nf[2] = {
            { "val", ty_T },
            { "next", mb_mono_ty_ptr(ctx, true, mb_mono_ty_adt(ctx, "", "Node", &at, 1u)) }
        };
        MbMonoStructDef nd = { "", "Node", &gp_t, 1u, nf, 2u, 0u };
        MbMonoFieldDef bf[2] = { { "cursor", ty_usize }, { "limit", ty_usize } };
        MbMonoStructDef bd = { "", "BumpAlloc", NULL, 0u, bf, 2u, 0u };

        CHECK(mb_mono_register_struct(ctx, &vd) == MB_MONO_OK);
        CHECK(mb_mono_register_struct(ctx, &ad) == MB_MONO_OK);
        CHECK(mb_mono_register_struct(ctx, &nd) == MB_MONO_OK);
        CHECK(mb_mono_register_struct(ctx, &bd) == MB_MONO_OK);
    }

    {
        MbMonoTypeId ptr_u8 = mb_mono_ty_ptr(ctx, true, ty_u8);
        MbMonoParamDef ap[2] = { { "size", ty_usize }, { "align", ty_usize } };
        MbMonoTraitMethodDef tm = { "alloc", MB_MSELF_REF_MUT, ap, 2u, ptr_u8, NULL, 0u };
        MbMonoTraitDef tr = { "Alloc", &tm, 1u };
        const char *mnames[1] = { "BumpAlloc__alloc" };
        MbMonoTypeId ty_bump = mb_mono_ty_adt(ctx, "", "BumpAlloc", NULL, 0u);
        MbMonoDynImplDef di = { "Alloc", ty_bump, NULL, mnames, 1u };
        CHECK(mb_mono_register_trait(ctx, &tr) == MB_MONO_OK);
        CHECK(mb_mono_register_dyn_impl(ctx, &di) == MB_MONO_OK);
    }

    {
        MbMonoParamDef p = { "v", ty_T };
        MbMonoFnDef push_fn;
        memset(&push_fn, 0, sizeof(push_fn));
        push_fn.module_path = "blaze_mem";
        push_fn.owner_type = "Vec";
        push_fn.name = "push";
        push_fn.owner_generics = &gp_t;
        push_fn.owner_generic_count = 1u;
        push_fn.self_kind = MB_MSELF_REF_MUT;
        push_fn.params = &p;
        push_fn.param_count = 1u;
        push_fn.ret_ty = ty_unit;
        push_fn.using_caps = &cap_alloc;
        push_fn.using_cap_count = 1u;
        CHECK(mb_mono_register_fn(ctx, &push_fn) == MB_MONO_OK);
    }

    {
        MbMonoGenericArg av_args[2] = { mb_mono_garg_type(ty_u64), mb_mono_garg_const(16) };
        MbMonoGenericArg v_u32 = mb_mono_garg_type(ty_u32);
        MbMonoGenericArg n_u64 = mb_mono_garg_type(ty_u64);
        MbMonoBodyOp ops[6];
        MbMonoFnDef main_fn;
        memset(ops, 0, sizeof(ops));

        ops[0].kind = MB_BOP_WITH_BEGIN;
        ops[0].cap_name = "alloc";
        ops[0].cap_type = "Alloc<'_>";
        ops[0].cap_c_expr = "bump";
        ops[0].cap_take_addr = true;

        ops[1].kind = MB_BOP_CALL;
        ops[1].callee_module = "blaze_mem";
        ops[1].callee_owner = "Vec";
        ops[1].callee_name = "push";
        ops[1].callee_args = &v_u32;
        ops[1].callee_arg_count = 1u;
        ops[1].call_args_c = "&vec, 7u";

        ops[2].kind = MB_BOP_USE_TYPE;
        ops[2].target_ty = mb_mono_ty_adt(ctx, "blaze_own", "ArrayVec", av_args, 2u);

        ops[3].kind = MB_BOP_USE_TYPE;
        ops[3].target_ty = mb_mono_ty_adt(ctx, "", "Node", &n_u64, 1u);

        ops[4].kind = MB_BOP_COERCE_DYN;
        ops[4].target_ty = mb_mono_ty_adt(ctx, "", "BumpAlloc", NULL, 0u);
        ops[4].trait_name = "Alloc";

        ops[5].kind = MB_BOP_WITH_END;

        memset(&main_fn, 0, sizeof(main_fn));
        main_fn.name = "main_entry";
        main_fn.ret_ty = ty_unit;
        main_fn.body_ops = ops;
        main_fn.body_op_count = 6u;
        CHECK(mb_mono_register_fn(ctx, &main_fn) == MB_MONO_OK);
    }

    CHECK(mb_mono_request_fn(ctx, "", "", "main_entry", NULL, 0u, NULL) == MB_MONO_OK);
    CHECK(mb_mono_run_worklist(ctx) == MB_MONO_OK);
    CHECK(mb_mono_emit_c99(ctx, out_c99) == MB_MONO_OK);

    for (i = 0u; i < mb_mono_inst_count(ctx); i += 1u) {
        const MbMonoInst *inst = mb_mono_get_inst(ctx, (MbMonoInstId)i);
        CHECK(mb_mono_is_valid_c99_ident(inst->c_symbol));
        CHECK(mb_mono_buf_push_cstr(out_order, inst->c_symbol));
        CHECK(mb_mono_buf_push_char(out_order, '\n'));
    }

    mb_mono_ctx_free(ctx);
}

static void test_determinism_and_stress_rehash(void) {
    MbMonoBuf c1, c2, o1, o2;
    mb_mono_buf_init(&c1);
    mb_mono_buf_init(&c2);
    mb_mono_buf_init(&o1);
    mb_mono_buf_init(&o2);

    build_full_scenario(&c1, &o1);
    build_full_scenario(&c2, &o2);

    CHECK(o1.len > 0u);
    CHECK(c1.len > 0u);
    CHECK(o1.len == o2.len);
    CHECK(c1.len == c2.len);
    CHECK(strcmp(mb_mono_buf_cstr(&o1), mb_mono_buf_cstr(&o2)) == 0);
    CHECK(strcmp(mb_mono_buf_cstr(&c1), mb_mono_buf_cstr(&c2)) == 0);

    mb_mono_buf_free(&c1);
    mb_mono_buf_free(&c2);
    mb_mono_buf_free(&o1);
    mb_mono_buf_free(&o2);

    /* Stress open-addressed hash table & FIFO worklist growth (512 distinct const instantiations) */
    {
        MbMonoCtx *ctx = mb_mono_ctx_new();
        MbMonoTypeId ty_u8 = mb_mono_ty_prim(ctx, MB_MPRIM_U8);
        MbMonoTypeId ty_T = mb_mono_ty_param(ctx, "T");
        MbMonoGenericParam gp[2] = { { "T", false }, { "N", true } };
        MbMonoFieldDef f = { "buf", mb_mono_ty_array_const_param(ctx, ty_T, "N") };
        MbMonoStructDef def = { "", "FixedBuf", gp, 2u, &f, 1u, 0u };
        int64_t n;

        CHECK(mb_mono_register_struct(ctx, &def) == MB_MONO_OK);
        for (n = 1; n <= 512; n += 1) {
            MbMonoGenericArg args[2] = { mb_mono_garg_type(ty_u8), mb_mono_garg_const(n) };
            MbMonoInstId id1 = MB_MONO_INST_NONE;
            MbMonoInstId id2 = MB_MONO_INST_NONE;
            CHECK(mb_mono_request_struct(ctx, "", "FixedBuf", args, 2u, &id1) == MB_MONO_OK);
            CHECK(mb_mono_request_struct(ctx, "", "FixedBuf", args, 2u, &id2) == MB_MONO_OK);
            CHECK(id1 == id2);
        }
        CHECK(mb_mono_run_worklist(ctx) == MB_MONO_OK);
        CHECK(mb_mono_inst_count(ctx) == 512u);
        CHECK(mb_mono_find_inst_by_symbol(ctx, "FixedBuf__u8__c512")->layout.size == 512u);
        mb_mono_ctx_free(ctx);
    }
}

/* =========================================================================
 * Test 8: Adversarial edge cases (generic method on generic struct,
 *         tuple-of-ADT topo order, 2D const array, unit enum, layout overflow)
 * ========================================================================= */

static void test_adversarial_edge_cases(void) {
    /* Part A: Vec<T>::map<U>, tuple containing ADT, 2D const array, unit enum */
    {
        MbMonoCtx *ctx = mb_mono_ctx_new();
        MbMonoTypeId ty_u8 = mb_mono_ty_prim(ctx, MB_MPRIM_U8);
        MbMonoTypeId ty_u32 = mb_mono_ty_prim(ctx, MB_MPRIM_U32);
        MbMonoTypeId ty_u64 = mb_mono_ty_prim(ctx, MB_MPRIM_U64);
        MbMonoTypeId ty_usize = mb_mono_ty_prim(ctx, MB_MPRIM_USIZE);
        MbMonoTypeId ty_T = mb_mono_ty_param(ctx, "T");
        MbMonoTypeId ty_U = mb_mono_ty_param(ctx, "U");
        MbMonoGenericParam gp_t = { "T", false };
        MbMonoGenericParam gp_u = { "U", false };
        MbMonoGenericParam gp_n = { "N", true };
        MbMonoGenericParam gp_ab[2] = { { "A", false }, { "B", false } };
        MbMonoBuf c99;

        /* Pair<A, B>, Vec<T>, Grid<const N>, Color (unit enum), Wrapper { entry: (Pair<u32, u64>, u8) } */
        {
            MbMonoFieldDef pf[2] = { { "a", mb_mono_ty_param(ctx, "A") }, { "b", mb_mono_ty_param(ctx, "B") } };
            MbMonoStructDef pd = { "", "Pair", gp_ab, 2u, pf, 2u, 0u };
            MbMonoFieldDef vf[3] = {
                { "ptr", mb_mono_ty_ptr(ctx, true, ty_T) },
                { "len", ty_usize },
                { "cap", ty_usize }
            };
            MbMonoStructDef vd = { "", "Vec", &gp_t, 1u, vf, 3u, 0u };
            MbMonoTypeId inner_row = mb_mono_ty_array(ctx, ty_u32, 4);
            MbMonoFieldDef gf = { "grid", mb_mono_ty_array_const_param(ctx, inner_row, "N") };
            MbMonoStructDef gd = { "", "Grid", &gp_n, 1u, &gf, 1u, 0u };
            MbMonoVariantDef cv[3] = {
                { "Red", 0u, NULL, 0u },
                { "Green", 1u, NULL, 0u },
                { "Blue", 2u, NULL, 0u }
            };
            MbMonoEnumDef cd = { "", "Color", NULL, 0u, cv, 3u };
            MbMonoGenericArg pair_args[2] = { mb_mono_garg_type(ty_u32), mb_mono_garg_type(ty_u64) };
            MbMonoTypeId ty_pair = mb_mono_ty_adt(ctx, "", "Pair", pair_args, 2u);
            MbMonoTypeId tup_elems[2] = { ty_pair, ty_u8 };
            MbMonoFieldDef wf = { "entry", mb_mono_ty_tuple(ctx, tup_elems, 2u) };
            MbMonoStructDef wd = { "", "Wrapper", NULL, 0u, &wf, 1u, 0u };

            CHECK(mb_mono_register_struct(ctx, &pd) == MB_MONO_OK);
            CHECK(mb_mono_register_struct(ctx, &vd) == MB_MONO_OK);
            CHECK(mb_mono_register_struct(ctx, &gd) == MB_MONO_OK);
            CHECK(mb_mono_register_enum(ctx, &cd) == MB_MONO_OK);
            CHECK(mb_mono_register_struct(ctx, &wd) == MB_MONO_OK);
        }

        /* fn Vec<T>::map<U>(&self, f: fn(T) -> U) -> Vec<U> */
        {
            MbMonoGenericArg arg_u = mb_mono_garg_type(ty_U);
            MbMonoTypeId ty_vec_u = mb_mono_ty_adt(ctx, "", "Vec", &arg_u, 1u);
            MbMonoTypeId ty_fn_t_u = mb_mono_ty_fn_ptr(ctx, &ty_T, 1u, ty_U);
            MbMonoParamDef fp = { "f", ty_fn_t_u };
            MbMonoFnDef map_def;
            memset(&map_def, 0, sizeof(map_def));
            map_def.owner_type = "Vec";
            map_def.name = "map";
            map_def.owner_generics = &gp_t;
            map_def.owner_generic_count = 1u;
            map_def.fn_generics = &gp_u;
            map_def.fn_generic_count = 1u;
            map_def.self_kind = MB_MSELF_REF;
            map_def.self_ty = MB_MONO_TYPE_NONE;
            map_def.params = &fp;
            map_def.param_count = 1u;
            map_def.ret_ty = ty_vec_u;
            CHECK(mb_mono_register_fn(ctx, &map_def) == MB_MONO_OK);
        }

        {
            MbMonoGenericArg map_args[2] = { mb_mono_garg_type(ty_u32), mb_mono_garg_type(ty_u64) };
            MbMonoGenericArg grid_arg = mb_mono_garg_const(8);
            CHECK(mb_mono_request_fn(ctx, "", "Vec", "map", map_args, 2u, NULL) == MB_MONO_OK);
            CHECK(mb_mono_request_struct(ctx, "", "Grid", &grid_arg, 1u, NULL) == MB_MONO_OK);
            CHECK(mb_mono_request_enum(ctx, "", "Color", NULL, 0u, NULL) == MB_MONO_OK);
            CHECK(mb_mono_request_struct(ctx, "", "Wrapper", NULL, 0u, NULL) == MB_MONO_OK);
        }

        CHECK(mb_mono_run_worklist(ctx) == MB_MONO_OK);

        CHECK(mb_mono_find_inst_by_symbol(ctx, "Vec__u32__map__u64") != NULL);
        CHECK(mb_mono_find_inst_by_symbol(ctx, "Vec__u32") != NULL);
        CHECK(mb_mono_find_inst_by_symbol(ctx, "Vec__u64") != NULL);
        CHECK(mb_mono_find_inst_by_symbol(ctx, "Grid__c8")->layout.size == 128u);
        CHECK(mb_mono_find_inst_by_symbol(ctx, "Grid__c8")->layout.align == 4u);
        CHECK(mb_mono_find_inst_by_symbol(ctx, "Color")->layout.size == 1u);
        CHECK(mb_mono_find_inst_by_symbol(ctx, "Color")->layout.align == 1u);
        CHECK(!mb_mono_find_inst_by_symbol(ctx, "Color")->layout.has_payload);
        CHECK(mb_mono_find_inst_by_symbol(ctx, "Wrapper")->layout.size == 24u);
        CHECK(mb_mono_find_inst_by_symbol(ctx, "Wrapper")->layout.align == 8u);

        mb_mono_buf_init(&c99);
        CHECK(mb_mono_emit_c99(ctx, &c99) == MB_MONO_OK);
        {
            const char *code = mb_mono_buf_cstr(&c99);
            size_t pos_pair = str_pos(code, "struct Pair__u32__u64 {");
            size_t pos_tup = str_pos(code, "typedef struct MbTup_tup2_");
            size_t pos_wrap = str_pos(code, "struct Wrapper {");
            CHECK(pos_pair < pos_tup);
            CHECK(pos_tup < pos_wrap);
            CHECK(str_contains(code, "uint32_t grid[8][4];"));
            CHECK(str_contains(code, "Vec__u64 Vec__u32__map__u64(const Vec__u32* self, void* f);"));
        }
        mb_mono_buf_free(&c99);
        mb_mono_ctx_free(ctx);
    }

    /* Part B: Overflow & NULL-guard checks */
    {
        MbMonoCtx *ctx = mb_mono_ctx_new();
        MbMonoTypeId ty_u64 = mb_mono_ty_prim(ctx, MB_MPRIM_U64);
        MbMonoFieldDef huge_f = { "big", mb_mono_ty_array(ctx, ty_u64, INT64_MAX) };
        MbMonoStructDef huge_def = { "", "Huge", NULL, 0u, &huge_f, 1u, 0u };
        MbMonoGenericParam gp_t = { "T", false };
        MbMonoFieldDef tf = { "v", mb_mono_ty_param(ctx, "T") };
        MbMonoStructDef tdef = { "", "Boxed", &gp_t, 1u, &tf, 1u, 0u };

        CHECK(mb_mono_register_struct(ctx, &huge_def) == MB_MONO_OK);
        CHECK(mb_mono_request_struct(ctx, "", "Huge", NULL, 0u, NULL) == MB_MONO_OK);
        CHECK(mb_mono_run_worklist(ctx) == MB_MONO_ERR_LAYOUT_OVERFLOW);

        /* Passing NULL args with arg_count > 0 or non-concrete param rejected cleanly */
        CHECK(mb_mono_register_struct(ctx, &tdef) == MB_MONO_OK);
        CHECK(mb_mono_request_struct(ctx, "", "Boxed", NULL, 1u, NULL) == MB_MONO_ERR_INVALID_ARG);
        {
            MbMonoVariantDef variant = { .name = "V", .field_count = 1u };
            MbMonoEnumDef en = { .name = "E", .variants = &variant, .variant_count = 1u };
            MbMonoBodyOp call = { .kind = MB_BOP_CALL, .callee_arg_count = 1u };
            MbMonoFnDef fn = { .name = "f", .body_ops = &call, .body_op_count = 1u };
            MbMonoTraitMethodDef method = { .name = "m", .using_cap_count = 1u };
            MbMonoTraitDef trait = { "Trait", &method, 1u };
            CHECK(mb_mono_register_enum(ctx, &en) == MB_MONO_ERR_INVALID_ARG);
            CHECK(mb_mono_register_fn(ctx, &fn) == MB_MONO_ERR_INVALID_ARG);
            CHECK(mb_mono_register_trait(ctx, &trait) == MB_MONO_ERR_INVALID_ARG);
        }
        {
            MbMonoGenericArg non_concrete = mb_mono_garg_type(mb_mono_ty_param(ctx, "T"));
            CHECK(mb_mono_request_struct(ctx, "", "Boxed", &non_concrete, 1u, NULL) == MB_MONO_ERR_UNBOUND_PARAM);
        }
        mb_mono_ctx_free(ctx);
    }
}

int main(void) {
    (void)printf("mblaze mono/using/dyn test suite:\n");
    RUN_TEST(test_mangling_and_collision_freedom);
    RUN_TEST(test_nested_vec_option_pair);
    RUN_TEST(test_const_generic_array_vec);
    RUN_TEST(test_recursive_pointer_vs_value_cycles);
    RUN_TEST(test_using_capabilities_and_with_shadowing);
    RUN_TEST(test_dyn_alloc_vtable_generation_and_dispatch);
    RUN_TEST(test_determinism_and_stress_rehash);
    RUN_TEST(test_adversarial_edge_cases);
    (void)printf("ALL %u TESTS PASSED (%u assertions)\n", g_tests_run, g_assertions);
    return 0;
}
