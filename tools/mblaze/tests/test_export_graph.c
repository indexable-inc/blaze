#include "export_graph.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint32_t g_tests_run = 0u;
static uint32_t g_assertions = 0u;

#define CHECK(cond) do {                                                        \
    g_assertions += 1u;                                                         \
    if (!(cond)) {                                                              \
        (void)fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #cond);   \
        exit(1);                                                                \
    }                                                                           \
} while (0)

#define RUN_TEST(fn) do {                                                       \
    (void)printf("  [RUN ] %s\n", #fn);                                         \
    fn();                                                                       \
    g_tests_run += 1u;                                                          \
    (void)printf("  [PASS] %s\n", #fn);                                         \
} while (0)

/* =========================================================================
 * Test 1: 3-Namespace Tuple Struct Re-Export & Same-Name Namespace Coexistence
 * ========================================================================= */

static void test_three_namespace_tuple_struct_and_coexistence(void) {
    MbExportGraph g;
    MbCrateId c;
    MbModId root;
    MbModId mod_a;
    MbModId mod_b;
    MbEgSolveStats st;
    MbEgResolveResult r;
    MbEgResolveResult all[MB_NS_COUNT];

    CHECK(mb_eg_init(&g));
    c = mb_eg_add_crate(&g, "ns_test", UINT64_C(1));
    CHECK(c != MB_CRATE_NONE);
    root = mb_eg_crate_root_mod(&g, c);
    CHECK(root != MB_MOD_NONE);

    mod_a = mb_eg_add_mod(&g, root, "a", MB_VIS_PUB, UINT64_C(2), "mb_ns__a");
    mod_b = mb_eg_add_mod(&g, root, "b", MB_VIS_PUB, UINT64_C(3), "mb_ns__b");
    CHECK(mod_a != MB_MOD_NONE && mod_b != MB_MOD_NONE);

    /* Tuple struct Foo(u32) lives in BOTH TYPE and VALUE with the SAME DefId */
    CHECK(mb_eg_add_tuple_struct(&g, mod_a, UINT64_C(10), "Foo", "mb_a__Foo", MB_VIS_PUB));

    /* Three distinct items sharing name "Bar" across TYPE, VALUE, MACRO */
    CHECK(mb_eg_add_item(&g, mod_a, UINT64_C(20), "Bar", "mb_a__Bar_ty", MB_SYM_STRUCT, 0u, MB_VIS_PUB));
    CHECK(mb_eg_add_item(&g, mod_a, UINT64_C(21), "Bar", "mb_a__Bar_fn", MB_SYM_FN, 0u, MB_VIS_PUB));
    CHECK(mb_eg_add_item(&g, mod_a, UINT64_C(22), "Bar", "mb_a__Bar_mac", MB_SYM_MACRO, 0u, MB_VIS_PUB));

    /* Partial visibility: pub struct Mixed (TYPE) + private fn Mixed (VALUE) */
    CHECK(mb_eg_add_item(&g, mod_a, UINT64_C(30), "Mixed", "mb_a__Mixed_ty", MB_SYM_STRUCT, 0u, MB_VIS_PUB));
    CHECK(mb_eg_add_item(&g, mod_a, UINT64_C(31), "Mixed", "mb_a__Mixed_fn", MB_SYM_FN, 0u, MB_VIS_PRIVATE));

    /* mod_b re-exports Foo, Bar (as Baz), and Mixed */
    CHECK(mb_eg_add_use_str(&g, mod_b, MB_VIS_PUB, "crate::a::Foo"));
    CHECK(mb_eg_add_use_str(&g, mod_b, MB_VIS_PUB, "crate::a::Bar as Baz"));
    CHECK(mb_eg_add_use_str(&g, mod_b, MB_VIS_PUB, "crate::a::Mixed"));

    st = mb_eg_solve(&g);
    CHECK(st.converged && !st.oom);
    CHECK(st.total_uses == 3u && st.resolved_uses == 3u && st.unresolved_uses == 0u);

    /* Tuple struct Foo is in BOTH TYPE and VALUE in mod_b */
    r = mb_eg_resolve_path_str(&g, root, "b::Foo", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(10));
    CHECK(r.resolved_ns == MB_NS_TYPE && strcmp(r.c_symbol, "mb_a__Foo") == 0);

    r = mb_eg_resolve_path_str(&g, root, "b::Foo", MB_NS_MASK_VALUE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(10));
    CHECK(r.resolved_ns == MB_NS_VALUE);

    r = mb_eg_resolve_path_str(&g, root, "b::Foo", MB_NS_MASK_MACRO);
    CHECK(r.status == MB_EG_RES_NOT_FOUND);

    /* Querying tuple struct with ALL mask resolves cleanly with both bits set */
    r = mb_eg_resolve_path_str(&g, root, "b::Foo", MB_NS_MASK_ALL);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(10));
    CHECK(r.matched_ns_mask == (uint8_t)(MB_NS_MASK_TYPE | MB_NS_MASK_VALUE));

    /* Aliased 3-namespace re-export Baz resolves to all 3 distinct DefIds */
    {
        const char *segs[2] = { "b", "Baz" };
        mb_eg_resolve_path_all_ns(&g, root, false, segs, 2u, all);
        CHECK(all[MB_NS_TYPE].status == MB_EG_RES_OK && all[MB_NS_TYPE].def_id == UINT64_C(20));
        CHECK(all[MB_NS_VALUE].status == MB_EG_RES_OK && all[MB_NS_VALUE].def_id == UINT64_C(21));
        CHECK(all[MB_NS_MACRO].status == MB_EG_RES_OK && all[MB_NS_MACRO].def_id == UINT64_C(22));
    }

    /* Querying Baz with MB_NS_MASK_ALL reports ambiguity between distinct DefIds */
    r = mb_eg_resolve_path_str(&g, root, "b::Baz", MB_NS_MASK_ALL);
    CHECK(r.status == MB_EG_RES_AMBIGUOUS);
    CHECK(r.def_id == UINT64_C(20) && r.ambig_def_id == UINT64_C(21));

    /* Partial visibility: Mixed re-exported TYPE only, private VALUE was NOT leaked */
    r = mb_eg_resolve_path_str(&g, root, "b::Mixed", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(30));
    r = mb_eg_resolve_path_str(&g, root, "b::Mixed", MB_NS_MASK_VALUE);
    CHECK(r.status == MB_EG_RES_NOT_FOUND);

    /* Inside mod_a itself, private Mixed VALUE is visible */
    r = mb_eg_resolve_path_str(&g, mod_a, "Mixed", MB_NS_MASK_VALUE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(31));

    mb_eg_free(&g);
}

/* =========================================================================
 * Test 2: 4-Hop Cross-Crate Chain
 * (blaze-own -> blaze-mem -> blaze-format-core -> parser -> blaze-typeck)
 * ========================================================================= */

static void test_four_hop_cross_crate_blaze_chain(void) {
    MbExportGraph g;
    MbCrateId c_own, c_mem, c_fmt, c_parser, c_typeck;
    MbModId r_own, r_mem, r_fmt, r_parser, r_typeck;
    MbModId m_own_arena, m_own_raw, m_mem_prelude, m_typeck_check;
    MbEgSolveStats st;
    MbEgResolveResult r;

    CHECK(mb_eg_init(&g));

    c_own = mb_eg_add_crate(&g, "blaze_own", UINT64_C(1000));
    c_mem = mb_eg_add_crate(&g, "blaze_mem", UINT64_C(2000));
    c_fmt = mb_eg_add_crate(&g, "blaze_format_core", UINT64_C(3000));
    c_parser = mb_eg_add_crate(&g, "parser", UINT64_C(4000));
    c_typeck = mb_eg_add_crate(&g, "blaze_typeck", UINT64_C(5000));

    r_own = mb_eg_crate_root_mod(&g, c_own);
    r_mem = mb_eg_crate_root_mod(&g, c_mem);
    r_fmt = mb_eg_crate_root_mod(&g, c_fmt);
    r_parser = mb_eg_crate_root_mod(&g, c_parser);
    r_typeck = mb_eg_crate_root_mod(&g, c_typeck);

    /* Wire --extern crate graph */
    CHECK(mb_eg_add_extern_crate(&g, c_mem, "blaze_own", c_own));
    CHECK(mb_eg_add_extern_crate(&g, c_fmt, "blaze_mem", c_mem));
    CHECK(mb_eg_add_extern_crate(&g, c_parser, "blaze_format_core", c_fmt));
    CHECK(mb_eg_add_extern_crate(&g, c_typeck, "parser", c_parser));

    /* Crate 1: blaze_own (private mod arena re-exported publicly + pub mod raw) */
    m_own_arena = mb_eg_add_mod(&g, r_own, "arena", MB_VIS_PRIVATE, UINT64_C(1001), "mb_own__arena");
    m_own_raw = mb_eg_add_mod(&g, r_own, "raw", MB_VIS_PUB, UINT64_C(1002), "mb_own__raw");
    CHECK(mb_eg_add_tuple_struct(&g, m_own_arena, UINT64_C(1010), "Arena", "mb_own__Arena", MB_VIS_PUB));
    CHECK(mb_eg_add_item(&g, m_own_arena, UINT64_C(1011), "Allocator", "mb_own__Allocator", MB_SYM_TRAIT, 0u, MB_VIS_PUB));
    CHECK(mb_eg_add_item(&g, m_own_arena, UINT64_C(1012), "DEFAULT_ALIGN", "mb_own__DEFAULT_ALIGN", MB_SYM_CONST, 0u, MB_VIS_PUB));
    CHECK(mb_eg_add_item(&g, m_own_arena, UINT64_C(1013), "alloc_vec", "mb_own__alloc_vec", MB_SYM_MACRO, 0u, MB_VIS_PUB));
    CHECK(mb_eg_add_item(&g, m_own_arena, UINT64_C(1014), "InternalHdr", "mb_own__InternalHdr", MB_SYM_STRUCT, 0u, MB_VIS_PUB_CRATE));
    CHECK(mb_eg_add_item(&g, m_own_raw, UINT64_C(1020), "RawPtr", "mb_own__raw__RawPtr", MB_SYM_STRUCT, 0u, MB_VIS_PUB));
    CHECK(mb_eg_add_use_str(&g, r_own, MB_VIS_PUB, "arena::{Arena, Allocator, DEFAULT_ALIGN, alloc_vec, InternalHdr}"));

    /* Crate 2: blaze_mem (glob + leading-colon alias + module alias + prelude) */
    CHECK(mb_eg_add_use_str(&g, r_mem, MB_VIS_PUB, "blaze_own::*"));
    CHECK(mb_eg_add_use_str(&g, r_mem, MB_VIS_PUB, "::blaze_own::Arena as BumpArena"));
    CHECK(mb_eg_add_use_str(&g, r_mem, MB_VIS_PUB, "blaze_own::raw as mem_raw"));
    m_mem_prelude = mb_eg_add_mod(&g, r_mem, "prelude", MB_VIS_PUB, UINT64_C(2001), "mb_mem__prelude");
    CHECK(mb_eg_add_use_str(&g, m_mem_prelude, MB_VIS_PUB, "crate::{BumpArena, Allocator, DEFAULT_ALIGN}"));

    /* Crate 3: blaze_format_core */
    CHECK(mb_eg_add_use_str(&g, r_fmt, MB_VIS_PUB, "blaze_mem::prelude::*"));
    CHECK(mb_eg_add_use_str(&g, r_fmt, MB_VIS_PUB, "blaze_mem::mem_raw::{self, RawPtr as WirePtr}"));
    CHECK(mb_eg_add_use_str(&g, r_fmt, MB_VIS_PUB, "blaze_mem::alloc_vec"));

    /* Crate 4: parser */
    CHECK(mb_eg_add_use_str(&g, r_parser, MB_VIS_PUB, "blaze_format_core::*"));
    CHECK(mb_eg_add_use_str(&g, r_parser, MB_VIS_PUB, "blaze_format_core::mem_raw::RawPtr"));

    /* Crate 5: blaze_typeck::check */
    m_typeck_check = mb_eg_add_mod(&g, r_typeck, "check", MB_VIS_PUB, UINT64_C(5001), "mb_typeck__check");
    CHECK(mb_eg_add_use_str(
        &g, m_typeck_check, MB_VIS_PRIVATE,
        "parser::{BumpArena, Allocator, DEFAULT_ALIGN, WirePtr, RawPtr, alloc_vec, mem_raw}"
    ));

    st = mb_eg_solve(&g);
    CHECK(st.converged && !st.oom);
    CHECK(st.ambiguous_slots == 0u);
    CHECK(st.iterations >= 4u);

    /* Verify every 4-hop transitive symbol inside blaze_typeck::check */
    r = mb_eg_resolve_path_str(&g, m_typeck_check, "BumpArena", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(1010) && strcmp(r.c_symbol, "mb_own__Arena") == 0);
    r = mb_eg_resolve_path_str(&g, m_typeck_check, "BumpArena", MB_NS_MASK_VALUE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(1010));

    r = mb_eg_resolve_path_str(&g, m_typeck_check, "Allocator", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(1011) && r.kind == MB_SYM_TRAIT);

    r = mb_eg_resolve_path_str(&g, m_typeck_check, "DEFAULT_ALIGN", MB_NS_MASK_VALUE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(1012) && r.kind == MB_SYM_CONST);

    r = mb_eg_resolve_path_str(&g, m_typeck_check, "alloc_vec", MB_NS_MASK_MACRO);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(1013) && r.kind == MB_SYM_MACRO);

    r = mb_eg_resolve_path_str(&g, m_typeck_check, "WirePtr", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(1020) && strcmp(r.c_symbol, "mb_own__raw__RawPtr") == 0);

    r = mb_eg_resolve_path_str(&g, m_typeck_check, "RawPtr", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(1020));

    /* Re-exported aliased module traversal (`mem_raw::RawPtr`) */
    r = mb_eg_resolve_path_str(&g, m_typeck_check, "mem_raw::RawPtr", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(1020));

    /* Private module `blaze_own::arena` is blocked across crates */
    r = mb_eg_resolve_path_str(&g, r_mem, "blaze_own::arena::Arena", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_PRIVATE && r.failed_seg_idx == 1u);

    /* `pub(crate)` item `InternalHdr` is visible in `blaze_own` but blocked in `blaze_mem` */
    r = mb_eg_resolve_path_str(&g, r_own, "InternalHdr", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(1014));
    r = mb_eg_resolve_path_str(&g, r_mem, "blaze_own::InternalHdr", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_PRIVATE);
    r = mb_eg_resolve_path_str(&g, r_mem, "InternalHdr", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_NOT_FOUND);

    mb_eg_free(&g);
}

/* =========================================================================
 * Test 3: Diamond Re-Export Deduplication vs True Glob Ambiguity
 * ========================================================================= */

static void test_diamond_dedup_vs_true_glob_ambiguity(void) {
    MbExportGraph g;
    MbCrateId c;
    MbModId root, mod_a, mod_b, mod_c, mod_m, mod_mixed, mod_ext;
    MbEgSolveStats st;
    MbEgResolveResult r;

    CHECK(mb_eg_init(&g));
    c = mb_eg_add_crate(&g, "diamond", UINT64_C(1));
    root = mb_eg_crate_root_mod(&g, c);

    mod_a = mb_eg_add_mod(&g, root, "a", MB_VIS_PUB, UINT64_C(2), NULL);
    mod_b = mb_eg_add_mod(&g, root, "b", MB_VIS_PUB, UINT64_C(3), NULL);
    mod_c = mb_eg_add_mod(&g, root, "c", MB_VIS_PUB, UINT64_C(4), NULL);
    mod_m = mb_eg_add_mod(&g, root, "m", MB_VIS_PUB, UINT64_C(5), NULL);
    mod_mixed = mb_eg_add_mod(&g, root, "mixed", MB_VIS_PUB, UINT64_C(6), NULL);
    mod_ext = mb_eg_add_mod(&g, root, "ext", MB_VIS_PUB, UINT64_C(7), NULL);

    /* Shared diamond item D (DefId 42) in mod_a */
    CHECK(mb_eg_add_item(&g, mod_a, UINT64_C(42), "Shared", "mb__Shared", MB_SYM_STRUCT, 0u, MB_VIS_PUB));

    /* Distinct colliding items named "Conflict" in mod_b and mod_c */
    CHECK(mb_eg_add_item(&g, mod_b, UINT64_C(100), "Conflict", "mb__b_Conflict", MB_SYM_STRUCT, 0u, MB_VIS_PUB));
    CHECK(mb_eg_add_item(&g, mod_c, UINT64_C(200), "Conflict", "mb__c_Conflict", MB_SYM_STRUCT, 0u, MB_VIS_PUB));

    /* Both mod_b and mod_c re-export A::Shared */
    CHECK(mb_eg_add_use_str(&g, mod_b, MB_VIS_PUB, "crate::a::Shared"));
    CHECK(mb_eg_add_use_str(&g, mod_c, MB_VIS_PUB, "crate::a::Shared"));

    /* mod_m globs BOTH mod_b (private) and mod_c (pub):
     * - Shared arrives from both paths with SAME DefId 42 -> deduped & widened to PUB!
     * - Conflict arrives with DefId 100 (private) and DefId 200 (pub) -> AMBIGUOUS inside mod_m,
     *   but ONLY DefId 200 is publicly exported to mod_ext! */
    CHECK(mb_eg_add_use_str(&g, mod_m, MB_VIS_PRIVATE, "crate::b::*"));
    CHECK(mb_eg_add_use_str(&g, mod_m, MB_VIS_PUB, "crate::c::*"));

    /* mod_mixed pub-globs BOTH mod_b and mod_c -> Conflict is ambiguous everywhere */
    CHECK(mb_eg_add_use_str(&g, mod_mixed, MB_VIS_PUB, "crate::b::*"));
    CHECK(mb_eg_add_use_str(&g, mod_mixed, MB_VIS_PUB, "crate::c::*"));

    st = mb_eg_solve(&g);
    CHECK(st.converged && !st.oom);
    CHECK(st.ambiguous_slots == 2u); /* Conflict in mod_m and Conflict in mod_mixed */

    /* Diamond Shared resolves unambiguously in mod_m AND publicly from mod_ext */
    r = mb_eg_resolve_path_str(&g, mod_m, "Shared", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(42));
    r = mb_eg_resolve_path_str(&g, mod_ext, "crate::m::Shared", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(42));

    /* True ambiguity in mod_m and mod_mixed */
    r = mb_eg_resolve_path_str(&g, mod_m, "Conflict", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_AMBIGUOUS);
    CHECK(r.def_id == UINT64_C(100) && r.ambig_def_id == UINT64_C(200));

    r = mb_eg_resolve_path_str(&g, mod_ext, "crate::mixed::Conflict", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_AMBIGUOUS);
    CHECK(r.def_id == UINT64_C(100) && r.ambig_def_id == UINT64_C(200));

    /* From outside mod_m, only the pub glob (mod_c -> DefId 200) is visible */
    r = mb_eg_resolve_path_str(&g, mod_ext, "crate::m::Conflict", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(200));

    mb_eg_free(&g);
}

/* =========================================================================
 * Test 4: Explicit-Shadows-Glob & Multi-Hop Shadowing (Zero False Ambiguity)
 * ========================================================================= */

static void test_explicit_shadows_glob_and_downstream(void) {
    MbExportGraph g;
    MbCrateId c;
    MbModId root, mod_a, mod_b, mod_c, mod_m, mod_consumer, mod_direct;
    MbEgSolveStats st;
    MbEgResolveResult r;

    CHECK(mb_eg_init(&g));
    c = mb_eg_add_crate(&g, "shadow", UINT64_C(1));
    root = mb_eg_crate_root_mod(&g, c);

    mod_a = mb_eg_add_mod(&g, root, "a", MB_VIS_PUB, UINT64_C(2), NULL);
    mod_b = mb_eg_add_mod(&g, root, "b", MB_VIS_PUB, UINT64_C(3), NULL);
    mod_c = mb_eg_add_mod(&g, root, "c", MB_VIS_PUB, UINT64_C(4), NULL);
    mod_m = mb_eg_add_mod(&g, root, "m", MB_VIS_PUB, UINT64_C(5), NULL);
    mod_consumer = mb_eg_add_mod(&g, root, "consumer", MB_VIS_PUB, UINT64_C(6), NULL);
    mod_direct = mb_eg_add_mod(&g, root, "direct", MB_VIS_PUB, UINT64_C(7), NULL);

    CHECK(mb_eg_add_item(&g, mod_a, UINT64_C(11), "Item", "mb__a_Item", MB_SYM_STRUCT, 0u, MB_VIS_PUB));
    CHECK(mb_eg_add_item(&g, mod_a, UINT64_C(12), "OnlyA", "mb__a_OnlyA", MB_SYM_STRUCT, 0u, MB_VIS_PUB));
    CHECK(mb_eg_add_item(&g, mod_b, UINT64_C(21), "Item", "mb__b_Item", MB_SYM_STRUCT, 0u, MB_VIS_PUB));

    /* Multi-hop explicit target: mod_c re-exports mod_b::Item */
    CHECK(mb_eg_add_use_str(&g, mod_c, MB_VIS_PUB, "crate::b::Item"));

    /* mod_m globs mod_a (resolves on round 1) AND explicitly re-exports mod_c::Item (resolves on round 2) */
    CHECK(mb_eg_add_use_str(&g, mod_m, MB_VIS_PUB, "crate::a::*"));
    CHECK(mb_eg_add_use_str(&g, mod_m, MB_VIS_PUB, "crate::c::Item"));

    /* mod_consumer globs mod_m: MUST see Item == DefId 21 cleanly, NOT ambiguous (11, 21)! */
    CHECK(mb_eg_add_use_str(&g, mod_consumer, MB_VIS_PUB, "crate::m::*"));

    /* mod_direct defines its own Item (DefId 31) AND globs mod_a + mod_b -> direct wins! */
    CHECK(mb_eg_add_item(&g, mod_direct, UINT64_C(31), "Item", "mb__direct_Item", MB_SYM_STRUCT, 0u, MB_VIS_PUB));
    CHECK(mb_eg_add_use_str(&g, mod_direct, MB_VIS_PRIVATE, "crate::a::*"));
    CHECK(mb_eg_add_use_str(&g, mod_direct, MB_VIS_PRIVATE, "crate::b::*"));

    st = mb_eg_solve(&g);
    CHECK(st.converged && !st.oom);
    CHECK(st.ambiguous_slots == 0u);

    r = mb_eg_resolve_path_str(&g, mod_m, "Item", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(21));
    r = mb_eg_resolve_path_str(&g, mod_m, "OnlyA", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(12));

    r = mb_eg_resolve_path_str(&g, mod_consumer, "Item", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(21));
    r = mb_eg_resolve_path_str(&g, mod_consumer, "OnlyA", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(12));

    r = mb_eg_resolve_path_str(&g, mod_direct, "Item", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(31));

    mb_eg_free(&g);
}

/* =========================================================================
 * Test 5: Cyclic Glob Termination (2-Cycle, 3-Cycle, Self-Glob & Oscillator)
 * ========================================================================= */

static void test_cyclic_glob_termination(void) {
    /* Part A: 2-way cyclic glob + 3-way cyclic glob + self-glob */
    {
        MbExportGraph g;
        MbCrateId c;
        MbModId root, mod_a, mod_b, mod_x, mod_y, mod_z, mod_self;
        MbEgSolveStats st;
        MbEgResolveResult r;

        CHECK(mb_eg_init(&g));
        c = mb_eg_add_crate(&g, "cycles", UINT64_C(1));
        root = mb_eg_crate_root_mod(&g, c);

        mod_a = mb_eg_add_mod(&g, root, "a", MB_VIS_PUB, UINT64_C(2), NULL);
        mod_b = mb_eg_add_mod(&g, root, "b", MB_VIS_PUB, UINT64_C(3), NULL);
        CHECK(mb_eg_add_item(&g, mod_a, UINT64_C(10), "FromA", "mb__FromA", MB_SYM_STRUCT, 0u, MB_VIS_PUB));
        CHECK(mb_eg_add_item(&g, mod_b, UINT64_C(20), "FromB", "mb__FromB", MB_SYM_FN, 0u, MB_VIS_PUB));
        CHECK(mb_eg_add_use_str(&g, mod_a, MB_VIS_PUB, "super::b::*"));
        CHECK(mb_eg_add_use_str(&g, mod_b, MB_VIS_PUB, "super::a::*"));

        /* 3-ring cycle: x -> y -> z -> x */
        mod_x = mb_eg_add_mod(&g, root, "x", MB_VIS_PUB, UINT64_C(4), NULL);
        mod_y = mb_eg_add_mod(&g, root, "y", MB_VIS_PUB, UINT64_C(5), NULL);
        mod_z = mb_eg_add_mod(&g, root, "z", MB_VIS_PUB, UINT64_C(6), NULL);
        CHECK(mb_eg_add_item(&g, mod_x, UINT64_C(30), "SymX", NULL, MB_SYM_STRUCT, 0u, MB_VIS_PUB));
        CHECK(mb_eg_add_item(&g, mod_y, UINT64_C(31), "SymY", NULL, MB_SYM_STRUCT, 0u, MB_VIS_PUB));
        CHECK(mb_eg_add_item(&g, mod_z, UINT64_C(32), "SymZ", NULL, MB_SYM_STRUCT, 0u, MB_VIS_PUB));
        CHECK(mb_eg_add_use_str(&g, mod_x, MB_VIS_PUB, "super::y::*"));
        CHECK(mb_eg_add_use_str(&g, mod_y, MB_VIS_PUB, "super::z::*"));
        CHECK(mb_eg_add_use_str(&g, mod_z, MB_VIS_PUB, "super::x::*"));

        /* Self-glob */
        mod_self = mb_eg_add_mod(&g, root, "self_m", MB_VIS_PUB, UINT64_C(7), NULL);
        CHECK(mb_eg_add_item(&g, mod_self, UINT64_C(40), "SelfSym", NULL, MB_SYM_STRUCT, 0u, MB_VIS_PUB));
        CHECK(mb_eg_add_use_str(&g, mod_self, MB_VIS_PUB, "self::*"));

        st = mb_eg_solve(&g);
        CHECK(st.converged && !st.oom);
        CHECK(st.iterations <= 8u);
        CHECK(st.cycle_breaks == 0u);
        CHECK(st.ambiguous_slots == 0u);

        r = mb_eg_resolve_path_str(&g, mod_a, "FromB", MB_NS_MASK_VALUE);
        CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(20));
        r = mb_eg_resolve_path_str(&g, mod_b, "FromA", MB_NS_MASK_TYPE);
        CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(10));

        r = mb_eg_resolve_path_str(&g, mod_x, "SymZ", MB_NS_MASK_TYPE);
        CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(32));
        r = mb_eg_resolve_path_str(&g, mod_z, "SymY", MB_NS_MASK_TYPE);
        CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(31));

        r = mb_eg_resolve_path_str(&g, mod_self, "SelfSym", MB_NS_MASK_TYPE);
        CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(40));

        mb_eg_free(&g);
    }

    /* Part B: Adversarial oscillating explicit-over-glob cycle terminates deterministically */
    {
        MbExportGraph g;
        MbCrateId c;
        MbModId root, mod_c, mod_d, mod_a, mod_b;
        MbEgSolveStats st;
        MbEgResolveResult r;

        CHECK(mb_eg_init(&g));
        c = mb_eg_add_crate(&g, "osc", UINT64_C(1));
        root = mb_eg_crate_root_mod(&g, c);

        mod_c = mb_eg_add_mod(&g, root, "c", MB_VIS_PUB, UINT64_C(2), NULL);
        mod_d = mb_eg_add_mod(&g, root, "d", MB_VIS_PUB, UINT64_C(3), NULL);
        mod_a = mb_eg_add_mod(&g, root, "a", MB_VIS_PUB, UINT64_C(4), NULL);
        mod_b = mb_eg_add_mod(&g, root, "b", MB_VIS_PUB, UINT64_C(5), NULL);

        CHECK(mb_eg_add_item(&g, mod_c, UINT64_C(101), "X", NULL, MB_SYM_STRUCT, 0u, MB_VIS_PUB));
        CHECK(mb_eg_add_item(&g, mod_d, UINT64_C(202), "X", NULL, MB_SYM_STRUCT, 0u, MB_VIS_PUB));

        CHECK(mb_eg_add_use_str(&g, mod_a, MB_VIS_PUB, "crate::c::*"));
        CHECK(mb_eg_add_use_str(&g, mod_a, MB_VIS_PUB, "crate::b::X"));
        CHECK(mb_eg_add_use_str(&g, mod_b, MB_VIS_PUB, "crate::d::*"));
        CHECK(mb_eg_add_use_str(&g, mod_b, MB_VIS_PUB, "crate::a::X"));

        st = mb_eg_solve(&g);
        CHECK(st.converged && !st.oom);
        CHECK(st.cycle_breaks > 0u);

        r = mb_eg_resolve_path_str(&g, mod_a, "X", MB_NS_MASK_TYPE);
        CHECK(r.status == MB_EG_RES_AMBIGUOUS);
        r = mb_eg_resolve_path_str(&g, mod_b, "X", MB_NS_MASK_TYPE);
        CHECK(r.status == MB_EG_RES_AMBIGUOUS);

        mb_eg_free(&g);
    }
}

/* =========================================================================
 * Test 6: Visibility Lattice, `super::super::`, `crate::`, and `::extern::`
 * ========================================================================= */

static void test_visibility_and_leading_paths(void) {
    MbExportGraph g;
    MbCrateId c_main, c_dep;
    MbModId root, outer, mid, leaf, mid_sib, root_sib, dep_root, local_dep;
    MbEgSolveStats st;
    MbEgResolveResult r;

    CHECK(mb_eg_init(&g));
    c_dep = mb_eg_add_crate(&g, "dep", UINT64_C(1));
    dep_root = mb_eg_crate_root_mod(&g, c_dep);
    CHECK(mb_eg_add_item(&g, dep_root, UINT64_C(900), "DepItem", "mb_dep__DepItem", MB_SYM_STRUCT, 0u, MB_VIS_PUB));

    c_main = mb_eg_add_crate(&g, "main_crate", UINT64_C(2));
    root = mb_eg_crate_root_mod(&g, c_main);
    CHECK(mb_eg_add_extern_crate(&g, c_main, "dep", c_dep));
    CHECK(mb_eg_add_extern_crate(&g, c_dep, "main_crate", c_main));

    outer = mb_eg_add_mod(&g, root, "outer", MB_VIS_PUB, UINT64_C(10), NULL);
    mid = mb_eg_add_mod(&g, outer, "mid", MB_VIS_PUB, UINT64_C(11), NULL);
    leaf = mb_eg_add_mod(&g, mid, "leaf", MB_VIS_PUB, UINT64_C(12), NULL);
    mid_sib = mb_eg_add_mod(&g, outer, "mid_sib", MB_VIS_PUB, UINT64_C(13), NULL);
    root_sib = mb_eg_add_mod(&g, root, "root_sib", MB_VIS_PUB, UINT64_C(14), NULL);

    /* Items at every visibility level */
    CHECK(mb_eg_add_item(&g, root, UINT64_C(100), "RootPriv", NULL, MB_SYM_FN, 0u, MB_VIS_PRIVATE));
    CHECK(mb_eg_add_item(&g, outer, UINT64_C(101), "OuterPriv", NULL, MB_SYM_STRUCT, 0u, MB_VIS_PRIVATE));
    CHECK(mb_eg_add_item(&g, mid, UINT64_C(102), "MidSuper", NULL, MB_SYM_STRUCT, 0u, MB_VIS_PUB_SUPER));
    CHECK(mb_eg_add_item(&g, mid, UINT64_C(103), "MidPriv", NULL, MB_SYM_FN, 0u, MB_VIS_PRIVATE));
    CHECK(mb_eg_add_item(&g, leaf, UINT64_C(104), "LeafCrate", NULL, MB_SYM_STRUCT, 0u, MB_VIS_PUB_CRATE));
    CHECK(mb_eg_add_item(&g, leaf, UINT64_C(105), "LeafPub", NULL, MB_SYM_STRUCT, 0u, MB_VIS_PUB));

    /* Local `mod dep` inside `root_sib` shadows `--extern dep` unless `::dep::` is used */
    local_dep = mb_eg_add_mod(&g, root_sib, "dep", MB_VIS_PRIVATE, UINT64_C(15), NULL);
    CHECK(mb_eg_add_item(&g, local_dep, UINT64_C(901), "DepItem", "mb_local_dep__DepItem", MB_SYM_STRUCT, 0u, MB_VIS_PUB));

    /* `leaf` uses `super::*` (pulls MidPriv & MidSuper) and `super::super::OuterPriv` */
    CHECK(mb_eg_add_use_str(&g, leaf, MB_VIS_PRIVATE, "super::*"));
    CHECK(mb_eg_add_use_str(&g, leaf, MB_VIS_PRIVATE, "super::super::OuterPriv"));
    CHECK(mb_eg_add_use_str(&g, leaf, MB_VIS_PRIVATE, "crate::RootPriv"));

    /* `root` attempts to re-export `LeafCrate` via `pub use`: MUST stay crate-only! */
    CHECK(mb_eg_add_use_str(&g, root, MB_VIS_PUB, "outer::mid::leaf::*"));

    st = mb_eg_solve(&g);
    CHECK(st.converged && !st.oom);

    /* Direct visibility checks */
    CHECK(mb_eg_is_visible(&g, outer, MB_VIS_PRIVATE, leaf));
    CHECK(!mb_eg_is_visible(&g, outer, MB_VIS_PRIVATE, root));
    CHECK(mb_eg_is_visible(&g, mid, MB_VIS_PUB_SUPER, mid_sib));
    CHECK(!mb_eg_is_visible(&g, mid, MB_VIS_PUB_SUPER, root_sib));
    CHECK(mb_eg_is_visible(&g, leaf, MB_VIS_PUB_CRATE, root_sib));
    CHECK(!mb_eg_is_visible(&g, leaf, MB_VIS_PUB_CRATE, dep_root));

    /* Chained `super::super::` and `use super::*` inside `leaf` */
    r = mb_eg_resolve_path_str(&g, leaf, "MidPriv", MB_NS_MASK_VALUE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(103));
    r = mb_eg_resolve_path_str(&g, leaf, "OuterPriv", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(101));
    r = mb_eg_resolve_path_str(&g, leaf, "RootPriv", MB_NS_MASK_VALUE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(100));
    r = mb_eg_resolve_path_str(&g, leaf, "super::super::super::RootPriv", MB_NS_MASK_VALUE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(100));

    /* Going past crate root with `super::` is MB_EG_RES_INVALID_PATH */
    r = mb_eg_resolve_path_str(&g, leaf, "super::super::super::super::RootPriv", MB_NS_MASK_VALUE);
    CHECK(r.status == MB_EG_RES_INVALID_PATH && r.failed_seg_idx == 3u);

    /* `pub(super)` MidSuper visible in mid_sib, blocked in root_sib */
    r = mb_eg_resolve_path_str(&g, mid_sib, "super::mid::MidSuper", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(102));
    r = mb_eg_resolve_path_str(&g, root_sib, "crate::outer::mid::MidSuper", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_PRIVATE);

    /* `pub(crate)` LeafCrate visible via root inside same crate, blocked from extern crate `dep` */
    r = mb_eg_resolve_path_str(&g, root_sib, "crate::LeafCrate", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(104));
    r = mb_eg_resolve_path_str(&g, dep_root, "main_crate::LeafCrate", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_PRIVATE);
    r = mb_eg_resolve_path_str(&g, dep_root, "main_crate::LeafPub", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(105));

    /* Local `mod dep` shadows extern crate `dep`, while `::dep::` hits extern crate */
    r = mb_eg_resolve_path_str(&g, root_sib, "dep::DepItem", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(901));
    r = mb_eg_resolve_path_str(&g, root_sib, "::dep::DepItem", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(900));

    /* In `leaf` (no local `dep`), bare `dep::DepItem` hits extern crate */
    r = mb_eg_resolve_path_str(&g, leaf, "dep::DepItem", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(900));

    mb_eg_free(&g);
}

/* =========================================================================
 * Test 7: Use-Trees (`{self, Foo, Bar as Baz}`), Enum Variants & Parser Guards
 * ========================================================================= */

static void test_use_trees_enum_variants_and_parser(void) {
    MbExportGraph g;
    MbCrateId c_ext, c_app;
    MbModId r_ext, r_app, mod_a, mod_b, mod_c, mod_d;
    MbEgSolveStats st;
    MbEgResolveResult r;

    CHECK(mb_eg_init(&g));
    c_ext = mb_eg_add_crate(&g, "ext_lib", UINT64_C(1));
    r_ext = mb_eg_crate_root_mod(&g, c_ext);
    CHECK(mb_eg_add_item(&g, r_ext, UINT64_C(500), "ExtType", "mb_ext__ExtType", MB_SYM_STRUCT, 0u, MB_VIS_PUB));

    c_app = mb_eg_add_crate(&g, "app", UINT64_C(2));
    r_app = mb_eg_crate_root_mod(&g, c_app);
    CHECK(mb_eg_add_extern_crate(&g, c_app, "ext_lib", c_ext));

    mod_a = mb_eg_add_mod(&g, r_app, "a", MB_VIS_PUB, UINT64_C(10), NULL);
    mod_b = mb_eg_add_mod(&g, mod_a, "b", MB_VIS_PUB, UINT64_C(11), NULL);
    mod_c = mb_eg_add_mod(&g, r_app, "c", MB_VIS_PUB, UINT64_C(12), NULL);
    mod_d = mb_eg_add_mod(&g, r_app, "d", MB_VIS_PUB, UINT64_C(13), NULL);

    CHECK(mb_eg_add_item(&g, mod_b, UINT64_C(20), "Foo", "mb_b__Foo", MB_SYM_STRUCT, 0u, MB_VIS_PUB));
    CHECK(mb_eg_add_item(&g, mod_b, UINT64_C(21), "Bar", "mb_b__Bar", MB_SYM_FN, 0u, MB_VIS_PUB));
    CHECK(mb_eg_add_item(&g, mod_b, UINT64_C(22), "Extra", "mb_b__Extra", MB_SYM_CONST, 0u, MB_VIS_PUB));

    /* Enum with variants */
    CHECK(mb_eg_add_item(&g, mod_a, UINT64_C(30), "TokenKind", "mb_a__TokenKind", MB_SYM_ENUM, 0u, MB_VIS_PUB));
    CHECK(mb_eg_add_enum_variant(&g, UINT64_C(30), UINT64_C(31), "Ident", "mb_a__TokenKind_Ident", 0u));
    CHECK(mb_eg_add_enum_variant(&g, UINT64_C(30), UINT64_C(32), "Number", "mb_a__TokenKind_Number", 0u));

    /* Structured `mb_eg_add_use_tree`: `pub use crate::a::b::{self, Foo, Bar as Baz};` */
    {
        const char *prefix[3] = { "crate", "a", "b" };
        MbEgUseTreeItem items[3];
        items[0].kind = MB_EG_USE_SELF;
        items[0].name = NULL;
        items[0].alias_or_null = NULL;
        items[1].kind = MB_EG_USE_NAME;
        items[1].name = "Foo";
        items[1].alias_or_null = NULL;
        items[2].kind = MB_EG_USE_NAME;
        items[2].name = "Bar";
        items[2].alias_or_null = "Baz";
        CHECK(mb_eg_add_use_tree(&g, mod_c, MB_VIS_PUB, false, prefix, 3u, items, 3u));
    }

    /* Nested string use-tree + extern crate re-export + aliased enum glob */
    CHECK(mb_eg_add_use_str(&g, mod_d, MB_VIS_PUB, "crate::a::{self as mod_a, TokenKind as TK};"));
    CHECK(mb_eg_add_use_str(&g, mod_d, MB_VIS_PUB, "self::TK::*;"));
    CHECK(mb_eg_add_use_str(&g, mod_d, MB_VIS_PUB, "ext_lib as re_ext;"));

    /* Malformed use strings MUST be rejected cleanly without corrupting state */
    CHECK(!mb_eg_add_use_str(&g, mod_d, MB_VIS_PUB, ""));
    CHECK(!mb_eg_add_use_str(&g, mod_d, MB_VIS_PUB, "a::"));
    CHECK(!mb_eg_add_use_str(&g, mod_d, MB_VIS_PUB, "a::* as bad"));
    CHECK(!mb_eg_add_use_str(&g, mod_d, MB_VIS_PUB, "a::{Foo"));
    CHECK(!mb_eg_add_use_str(&g, mod_d, MB_VIS_PUB, "a::Foo as crate"));
    CHECK(!mb_eg_add_use_str(&g, mod_d, MB_VIS_PUB, "crate::self"));

    st = mb_eg_solve(&g);
    CHECK(st.converged && !st.oom);

    /* mod_c has `b` (via self), `Foo`, and `Baz` (alias of Bar) */
    r = mb_eg_resolve_path_str(&g, r_app, "c::b::Extra", MB_NS_MASK_VALUE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(22));
    r = mb_eg_resolve_path_str(&g, r_app, "c::Foo", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(20));
    r = mb_eg_resolve_path_str(&g, r_app, "c::Baz", MB_NS_MASK_VALUE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(21));

    /* mod_d has `mod_a`, aliased enum variants `Ident`/`Number`, and re-exported extern crate `re_ext` */
    r = mb_eg_resolve_path_str(&g, r_app, "d::mod_a::TokenKind::Ident", MB_NS_MASK_VALUE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(31));
    r = mb_eg_resolve_path_str(&g, r_app, "d::Number", MB_NS_MASK_VALUE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(32) && r.kind == MB_SYM_VARIANT);
    r = mb_eg_resolve_path_str(&g, r_app, "d::re_ext::ExtType", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(500));

    mb_eg_free(&g);
}

/* =========================================================================
 * Test 8: `mb_eg_list_in_scope_traits` & `mb_eg_list_mod_exports`
 * ========================================================================= */

static void test_list_in_scope_traits_and_mod_exports(void) {
    MbExportGraph g;
    MbCrateId c;
    MbModId root, prelude, traits_mod, user_mod, ext_mod;
    MbEgSolveStats st;
    MbEgTraitEntry traits[16];
    MbEgExportEntry exports[16];
    size_t count;

    CHECK(mb_eg_init(&g));
    c = mb_eg_add_crate(&g, "trait_scope", UINT64_C(1));
    root = mb_eg_crate_root_mod(&g, c);

    prelude = mb_eg_add_mod(&g, root, "prelude", MB_VIS_PUB, UINT64_C(2), NULL);
    traits_mod = mb_eg_add_mod(&g, root, "traits", MB_VIS_PUB, UINT64_C(3), NULL);
    user_mod = mb_eg_add_mod(&g, root, "user", MB_VIS_PUB, UINT64_C(4), NULL);
    ext_mod = mb_eg_add_mod(&g, root, "ext", MB_VIS_PUB, UINT64_C(5), NULL);

    /* Trait in root NOT imported into user_mod (must NOT appear in user_mod!) */
    CHECK(mb_eg_add_item(&g, root, UINT64_C(999), "RootOnlyTrait", NULL, MB_SYM_TRAIT, 0u, MB_VIS_PUB));

    /* Traits in `traits` module */
    CHECK(mb_eg_add_item(&g, traits_mod, UINT64_C(10), "ExplicitTrait", "mb__ExplicitTrait", MB_SYM_TRAIT, 0u, MB_VIS_PUB));
    CHECK(mb_eg_add_item(&g, traits_mod, UINT64_C(20), "AliasedTrait", "mb__AliasedTrait", MB_SYM_TRAIT, 0u, MB_VIS_PUB));
    CHECK(mb_eg_add_item(&g, traits_mod, UINT64_C(30), "AnonTrait1", "mb__AnonTrait1", MB_SYM_TRAIT, 0u, MB_VIS_PUB));
    CHECK(mb_eg_add_item(&g, traits_mod, UINT64_C(40), "AnonTrait2", "mb__AnonTrait2", MB_SYM_TRAIT, 0u, MB_VIS_PUB));

    /* Prelude traits (one will be shadowed by a struct in user_mod!) */
    CHECK(mb_eg_add_item(&g, prelude, UINT64_C(50), "PreludeTrait", "mb__PreludeTrait", MB_SYM_TRAIT, 0u, MB_VIS_PUB));
    CHECK(mb_eg_add_item(&g, prelude, UINT64_C(60), "ShadowedTrait", "mb__ShadowedTrait", MB_SYM_TRAIT, 0u, MB_VIS_PUB));

    /* Local items in user_mod */
    CHECK(mb_eg_add_item(&g, user_mod, UINT64_C(5), "LocalTrait", "mb__LocalTrait", MB_SYM_TRAIT, 0u, MB_VIS_PUB));
    CHECK(mb_eg_add_item(&g, user_mod, UINT64_C(61), "ShadowedTrait", "mb__ShadowedStruct", MB_SYM_STRUCT, 0u, MB_VIS_PRIVATE));

    /* Imports in user_mod */
    CHECK(mb_eg_add_use_str(&g, user_mod, MB_VIS_PUB, "crate::traits::ExplicitTrait"));
    CHECK(mb_eg_add_use_str(&g, user_mod, MB_VIS_PRIVATE, "crate::traits::AliasedTrait as MyAlias"));
    CHECK(mb_eg_add_use_str(&g, user_mod, MB_VIS_PRIVATE, "crate::traits::AnonTrait1 as _"));
    CHECK(mb_eg_add_use_str(&g, user_mod, MB_VIS_PRIVATE, "crate::traits::AnonTrait2 as _"));
    CHECK(mb_eg_add_use_str(&g, user_mod, MB_VIS_PRIVATE, "crate::prelude::*"));
    /* Duplicate anonymous import of LocalTrait must deduplicate & keep named bound_name */
    CHECK(mb_eg_add_use_str(&g, user_mod, MB_VIS_PRIVATE, "self::LocalTrait as _"));

    st = mb_eg_solve(&g);
    CHECK(st.converged && !st.oom);
    CHECK(st.ambiguous_slots == 0u);

    /* Query total count with (NULL, 0) */
    count = mb_eg_list_in_scope_traits(&g, user_mod, NULL, 0u);
    CHECK(count == 6u);

    /* Query full list (deterministically sorted by ascending DefId) */
    count = mb_eg_list_in_scope_traits(&g, user_mod, traits, 16u);
    CHECK(count == 6u);

    CHECK(traits[0].def_id == UINT64_C(5) && strcmp(traits[0].name, "LocalTrait") == 0 && strcmp(traits[0].bound_name, "LocalTrait") == 0);
    CHECK(traits[1].def_id == UINT64_C(10) && strcmp(traits[1].name, "ExplicitTrait") == 0);
    CHECK(traits[2].def_id == UINT64_C(20) && strcmp(traits[2].name, "AliasedTrait") == 0 && strcmp(traits[2].bound_name, "MyAlias") == 0);
    CHECK(traits[3].def_id == UINT64_C(30) && strcmp(traits[3].name, "AnonTrait1") == 0 && strcmp(traits[3].bound_name, "_") == 0);
    CHECK(traits[4].def_id == UINT64_C(40) && strcmp(traits[4].name, "AnonTrait2") == 0 && strcmp(traits[4].bound_name, "_") == 0);
    CHECK(traits[5].def_id == UINT64_C(50) && strcmp(traits[5].name, "PreludeTrait") == 0);

    /* Truncated buffer returns full count while only filling out_cap slots */
    {
        MbEgTraitEntry small_buf[2];
        count = mb_eg_list_in_scope_traits(&g, user_mod, small_buf, 2u);
        CHECK(count == 6u);
        CHECK(small_buf[0].def_id == UINT64_C(5) && small_buf[1].def_id == UINT64_C(10));
    }

    /* Anonymous "_" is NOT bound as a resolvable name */
    CHECK(mb_eg_resolve_path_str(&g, user_mod, "_", MB_NS_MASK_ALL).status == MB_EG_RES_NOT_FOUND);

    /* `mb_eg_list_mod_exports`: ext_mod sees only pub exports of user_mod (ExplicitTrait, LocalTrait) */
    count = mb_eg_list_mod_exports(&g, user_mod, ext_mod, MB_NS_MASK_ALL, exports, 16u);
    CHECK(count == 2u);
    CHECK(strcmp(exports[0].bound_name, "ExplicitTrait") == 0 && exports[0].def_id == UINT64_C(10));
    CHECK(strcmp(exports[1].bound_name, "LocalTrait") == 0 && exports[1].def_id == UINT64_C(5));

    mb_eg_free(&g);
}

/* =========================================================================
 * Test 9: Scale, Hash Growth, Re-Solve Determinism & Helper Strings
 * ========================================================================= */

static void test_scale_and_re_solve_determinism(void) {
    MbExportGraph g;
    MbCrateId crates[4];
    MbModId roots[4];
    MbModId subs[16];
    uint32_t i;
    MbEgSolveStats st;
    MbEgResolveResult r;

    CHECK(mb_eg_init(&g));
    for (i = 0u; i < 4u; ++i) {
        char cname[32];
        (void)snprintf(cname, sizeof(cname), "crate_%u", i);
        crates[i] = mb_eg_add_crate(&g, cname, MB_DEF_NONE);
        CHECK(crates[i] != MB_CRATE_NONE);
        roots[i] = mb_eg_crate_root_mod(&g, crates[i]);
        CHECK(roots[i] != MB_MOD_NONE);
        if (i > 0u) {
            char dep_name[32];
            (void)snprintf(dep_name, sizeof(dep_name), "crate_%u", i - 1u);
            CHECK(mb_eg_add_extern_crate(&g, crates[i], dep_name, crates[i - 1u]));
        }
    }

    /* Populate 16 submodules under crate_0 with 16 items each (256 items total) */
    for (i = 0u; i < 16u; ++i) {
        char mname[32];
        char use_expr[64];
        uint32_t j;
        (void)snprintf(mname, sizeof(mname), "sub_%u", i);
        subs[i] = mb_eg_add_mod(&g, roots[0], mname, MB_VIS_PUB, MB_DEF_NONE, NULL);
        CHECK(subs[i] != MB_MOD_NONE);

        for (j = 0u; j < 16u; ++j) {
            char iname[32];
            char csym[64];
            MbDefId did = UINT64_C(10000) + (uint64_t)i * UINT64_C(100) + (uint64_t)j;
            (void)snprintf(iname, sizeof(iname), "Sym_%u_%u", i, j);
            (void)snprintf(csym, sizeof(csym), "mb_c0__s%u__Sym_%u_%u", i, i, j);
            CHECK(mb_eg_add_item(&g, subs[i], did, iname, csym, MB_SYM_STRUCT, 0u, MB_VIS_PUB));
        }

        (void)snprintf(use_expr, sizeof(use_expr), "sub_%u::*", i);
        CHECK(mb_eg_add_use_str(&g, roots[0], MB_VIS_PUB, use_expr));
    }

    /* Chain glob re-exports crate_0 -> crate_1 -> crate_2 -> crate_3 */
    CHECK(mb_eg_add_use_str(&g, roots[1], MB_VIS_PUB, "crate_0::*"));
    CHECK(mb_eg_add_use_str(&g, roots[2], MB_VIS_PUB, "crate_1::*"));
    CHECK(mb_eg_add_use_str(&g, roots[3], MB_VIS_PUB, "crate_2::*"));

    st = mb_eg_solve(&g);
    CHECK(st.converged && !st.oom);
    CHECK(st.ambiguous_slots == 0u);

    /* Verify all 256 items arrived in crate_3 */
    for (i = 0u; i < 16u; ++i) {
        uint32_t j;
        for (j = 0u; j < 16u; ++j) {
            char iname[32];
            MbDefId expected = UINT64_C(10000) + (uint64_t)i * UINT64_C(100) + (uint64_t)j;
            (void)snprintf(iname, sizeof(iname), "Sym_%u_%u", i, j);
            r = mb_eg_resolve_path_str(&g, roots[3], iname, MB_NS_MASK_TYPE);
            CHECK(r.status == MB_EG_RES_OK && r.def_id == expected);
        }
    }

    /* Add a new item dynamically and re-solve: must cleanly update crate_3 */
    CHECK(mb_eg_add_item(&g, subs[15], UINT64_C(99999), "LateAdded", "mb_late", MB_SYM_TRAIT, 0u, MB_VIS_PUB));
    st = mb_eg_solve(&g);
    CHECK(st.converged && !st.oom);
    r = mb_eg_resolve_path_str(&g, roots[3], "LateAdded", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(99999) && r.kind == MB_SYM_TRAIT);

    /* Verify helper string functions */
    CHECK(strcmp(mb_eg_res_status_str(MB_EG_RES_OK), "ok") == 0);
    CHECK(strcmp(mb_eg_res_status_str(MB_EG_RES_AMBIGUOUS), "ambiguous") == 0);
    CHECK(strcmp(mb_eg_sym_kind_str(MB_SYM_TRAIT), "trait") == 0);
    CHECK(strcmp(mb_eg_sym_kind_str(MB_SYM_MACRO), "macro") == 0);

    mb_eg_free(&g);
}

/* =========================================================================
 * Test 10: Adversarial Edge Cases (Mod+Fn Coexistence, Facade Re-Exports,
 *          Colliding Glob Traits, `crate::{self as ...}`, Direct+Explicit)
 * ========================================================================= */

static void test_adversarial_edge_cases(void) {
    MbExportGraph g;
    MbCrateId c_lib, c_user;
    MbModId r_lib, r_user, m_priv, m_sub, m_foo, m_t1, m_t2, m_dup, m_child;
    MbEgSolveStats st;
    MbEgResolveResult r;
    MbEgTraitEntry traits[8];
    size_t n;

    CHECK(mb_eg_init(&g));
    c_lib = mb_eg_add_crate(&g, "facade_lib", UINT64_C(1));
    r_lib = mb_eg_crate_root_mod(&g, c_lib);
    c_user = mb_eg_add_crate(&g, "facade_user", UINT64_C(2));
    r_user = mb_eg_crate_root_mod(&g, c_user);
    CHECK(mb_eg_add_extern_crate(&g, c_user, "facade_lib", c_lib));

    /* Private module containing a pub submodule, publicly re-exported as facade */
    m_priv = mb_eg_add_mod(&g, r_lib, "priv_impl", MB_VIS_PRIVATE, UINT64_C(10), NULL);
    m_sub = mb_eg_add_mod(&g, m_priv, "sub", MB_VIS_PUB, UINT64_C(11), NULL);
    CHECK(mb_eg_add_item(&g, m_sub, UINT64_C(12), "Widget", "mb__Widget", MB_SYM_STRUCT, 0u, MB_VIS_PUB));
    CHECK(mb_eg_add_use_str(&g, r_lib, MB_VIS_PUB, "priv_impl::sub as pub_sub"));

    /* `mod foo` (TYPE) coexisting with `fn foo()` (VALUE) */
    m_foo = mb_eg_add_mod(&g, r_lib, "foo", MB_VIS_PUB, UINT64_C(20), NULL);
    CHECK(mb_eg_add_item(&g, r_lib, UINT64_C(21), "foo", "mb__fn_foo", MB_SYM_FN, 0u, MB_VIS_PUB));
    CHECK(mb_eg_add_item(&g, m_foo, UINT64_C(22), "Inner", "mb__foo_Inner", MB_SYM_STRUCT, 0u, MB_VIS_PUB));

    /* Colliding glob-imported traits (both named `SameTrait`) */
    m_t1 = mb_eg_add_mod(&g, r_lib, "t1", MB_VIS_PUB, UINT64_C(30), NULL);
    m_t2 = mb_eg_add_mod(&g, r_lib, "t2", MB_VIS_PUB, UINT64_C(31), NULL);
    CHECK(mb_eg_add_item(&g, m_t1, UINT64_C(32), "SameTrait", "mb__t1_SameTrait", MB_SYM_TRAIT, 0u, MB_VIS_PUB));
    CHECK(mb_eg_add_item(&g, m_t2, UINT64_C(33), "SameTrait", "mb__t2_SameTrait", MB_SYM_TRAIT, 0u, MB_VIS_PUB));

    /* Module with colliding glob traits + `crate::{self as root_alias}` + `super::{self as ...}` */
    m_child = mb_eg_add_mod(&g, m_foo, "child", MB_VIS_PUB, UINT64_C(40), NULL);
    CHECK(mb_eg_add_use_str(&g, m_child, MB_VIS_PRIVATE, "crate::t1::*"));
    CHECK(mb_eg_add_use_str(&g, m_child, MB_VIS_PRIVATE, "crate::t2::*"));
    CHECK(mb_eg_add_use_str(&g, m_child, MB_VIS_PRIVATE, "crate::{self as root_alias}"));
    CHECK(mb_eg_add_use_str(&g, m_child, MB_VIS_PRIVATE, "super::{self as parent_alias}"));

    /* Direct def + distinct explicit `use` -> AMBIGUOUS; direct def + `use self::Same` -> OK */
    m_dup = mb_eg_add_mod(&g, r_lib, "dup", MB_VIS_PUB, UINT64_C(50), NULL);
    CHECK(mb_eg_add_item(&g, m_dup, UINT64_C(51), "Clash", NULL, MB_SYM_STRUCT, 0u, MB_VIS_PUB));
    CHECK(mb_eg_add_item(&g, m_dup, UINT64_C(52), "SelfOk", NULL, MB_SYM_STRUCT, 0u, MB_VIS_PUB));
    CHECK(mb_eg_add_use_str(&g, m_dup, MB_VIS_PRIVATE, "crate::foo::Inner as Clash"));
    CHECK(mb_eg_add_use_str(&g, m_dup, MB_VIS_PRIVATE, "self::SelfOk"));

    /* Keyword `as` cannot be used as an alias */
    CHECK(!mb_eg_add_use_str(&g, m_dup, MB_VIS_PRIVATE, "crate::foo::Inner as as"));

    st = mb_eg_solve(&g);
    CHECK(st.converged && !st.oom);

    /* External user accesses facade `facade_lib::pub_sub::Widget`, blocked on `priv_impl` */
    r = mb_eg_resolve_path_str(&g, r_user, "facade_lib::pub_sub::Widget", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(12));
    r = mb_eg_resolve_path_str(&g, r_user, "facade_lib::priv_impl::sub::Widget", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_PRIVATE && r.failed_seg_idx == 1u);

    /* `mod foo` + `fn foo()` coexistence */
    r = mb_eg_resolve_path_str(&g, r_lib, "foo", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(20) && r.kind == MB_SYM_MOD);
    r = mb_eg_resolve_path_str(&g, r_lib, "foo", MB_NS_MASK_VALUE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(21) && r.kind == MB_SYM_FN);
    r = mb_eg_resolve_path_str(&g, r_lib, "foo::Inner", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(22));

    /* `crate::{self as root_alias}` and `super::{self as parent_alias}` */
    r = mb_eg_resolve_path_str(&g, m_child, "root_alias::foo", MB_NS_MASK_VALUE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(21));
    r = mb_eg_resolve_path_str(&g, m_child, "parent_alias::Inner", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(22));

    /* Both colliding glob traits are surfaced by `list_in_scope_traits` for method dispatch */
    n = mb_eg_list_in_scope_traits(&g, m_child, traits, 8u);
    CHECK(n == 2u);
    CHECK(traits[0].def_id == UINT64_C(32) && traits[1].def_id == UINT64_C(33));

    /* Direct + distinct explicit is AMBIGUOUS; direct + `use self::SelfOk` is OK */
    r = mb_eg_resolve_path_str(&g, m_dup, "Clash", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_AMBIGUOUS);
    r = mb_eg_resolve_path_str(&g, m_dup, "SelfOk", MB_NS_MASK_TYPE);
    CHECK(r.status == MB_EG_RES_OK && r.def_id == UINT64_C(52));

    mb_eg_free(&g);
}

int main(void) {
    (void)printf("Running mblaze export_graph test suite...\n");

    RUN_TEST(test_three_namespace_tuple_struct_and_coexistence);
    RUN_TEST(test_four_hop_cross_crate_blaze_chain);
    RUN_TEST(test_diamond_dedup_vs_true_glob_ambiguity);
    RUN_TEST(test_explicit_shadows_glob_and_downstream);
    RUN_TEST(test_cyclic_glob_termination);
    RUN_TEST(test_visibility_and_leading_paths);
    RUN_TEST(test_use_trees_enum_variants_and_parser);
    RUN_TEST(test_list_in_scope_traits_and_mod_exports);
    RUN_TEST(test_scale_and_re_solve_determinism);
    RUN_TEST(test_adversarial_edge_cases);

    (void)printf("ALL %u TESTS PASSED (%u assertions).\n", g_tests_run, g_assertions);
    return 0;
}
