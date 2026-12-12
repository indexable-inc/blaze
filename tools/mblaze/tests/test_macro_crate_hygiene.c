#include "../src/arena.h"
#include "../src/ast.h"
#include "../src/emit_c99.h"
#include "../src/lexer.h"
#include "../src/macro.h"
#include "../src/parser.h"
#include "../src/resolve.h"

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

static bool toklist_contains_pair(const MbTokenList *tl, MbTokKind k0, const char *t0,
                                  MbTokKind k1, const char *t1,
                                  MbTokKind k2, const char *t2) {
    size_t i;
    for (i = 0u; i + 2u < tl->len; i += 1u) {
        if (tl->items[i].kind == k0 && mb_str_eq_cstr(tl->items[i].text, t0) &&
            tl->items[i + 1u].kind == k1 && mb_str_eq_cstr(tl->items[i + 1u].text, t1) &&
            tl->items[i + 2u].kind == k2 && mb_str_eq_cstr(tl->items[i + 2u].text, t2)) {
            return true;
        }
    }
    return false;
}

static void test_extern_dollar_crate_token_expansion(void) {
    static const char *ext_src =
        "#[macro_export]\n"
        "macro_rules! soa_box {\n"
        "    ($Name:ident, $T:ty) => {\n"
        "        pub struct $Name {\n"
        "            raw: $crate::UnmanagedSoa<$T>,\n"
        "            local: crate::CallerLocal,\n"
        "        }\n"
        "    };\n"
        "}\n"
        "soa_box!(InternalBox, u32);\n";

    static const char *root_src =
        "soa_box!(DownstreamBox, u64);\n";

    MbArena arena;
    MbMacroEnv env;
    MbTokenList ext_raw, ext_out, root_raw, root_out;

    mb_arena_init(&arena, 16384u);
    mb_macro_env_init(&env);
    memset(&ext_raw, 0, sizeof(ext_raw));
    memset(&ext_out, 0, sizeof(ext_out));
    memset(&root_raw, 0, sizeof(root_raw));
    memset(&root_out, 0, sizeof(root_out));

    /* Expand inside defining extern crate `blaze_own`: `$crate` stays `crate`. */
    mb_macro_env_set_current_crate(&env, mb_str_from_cstr("blaze_own"));
    CHECK(mb_lex_all(&arena, "ext_blaze_own.rs", ext_src, strlen(ext_src), &ext_raw, stderr));
    mb_prescan_macros(&arena, "ext_blaze_own.rs", &ext_raw, &env);
    CHECK(mb_expand_macros(&arena, "ext_blaze_own.rs", &ext_raw, &ext_out, &env, stderr));
    CHECK(toklist_contains_pair(&ext_out,
                                MB_TOK_KW_CRATE, "crate",
                                MB_TOK_COLONCOLON, "::",
                                MB_TOK_IDENT, "UnmanagedSoa"));
    CHECK(!toklist_contains_pair(&ext_out,
                                 MB_TOK_IDENT, "blaze_own",
                                 MB_TOK_COLONCOLON, "::",
                                 MB_TOK_IDENT, "UnmanagedSoa"));

    /* Expand inside downstream root crate: `$crate` becomes `blaze_own`, plain `crate` stays `crate`. */
    mb_macro_env_set_current_crate(&env, mb_str_empty());
    CHECK(mb_lex_all(&arena, "root.rs", root_src, strlen(root_src), &root_raw, stderr));
    mb_prescan_macros(&arena, "root.rs", &root_raw, &env);
    CHECK(mb_expand_macros(&arena, "root.rs", &root_raw, &root_out, &env, stderr));
    CHECK(toklist_contains_pair(&root_out,
                                MB_TOK_IDENT, "blaze_own",
                                MB_TOK_COLONCOLON, "::",
                                MB_TOK_IDENT, "UnmanagedSoa"));
    CHECK(!toklist_contains_pair(&root_out,
                                 MB_TOK_KW_CRATE, "crate",
                                 MB_TOK_COLONCOLON, "::",
                                 MB_TOK_IDENT, "UnmanagedSoa"));
    CHECK(toklist_contains_pair(&root_out,
                                MB_TOK_KW_CRATE, "crate",
                                MB_TOK_COLONCOLON, "::",
                                MB_TOK_IDENT, "CallerLocal"));

    mb_macro_env_free(&env);
    mb_arena_free_all(&arena);
}

static void test_nested_cross_crate_dollar_crate_hygiene(void) {
    static const char *ext_a_src =
        "#[macro_export]\n"
        "macro_rules! helper {\n"
        "    () => { $crate::FROM_A };\n"
        "}\n"
        "#[macro_export]\n"
        "macro_rules! outer_a {\n"
        "    () => { ($crate::helper!(), ext_b::wrap_b!($crate::TAG_A)) };\n"
        "}\n";

    static const char *ext_b_src =
        "#[macro_export]\n"
        "macro_rules! helper {\n"
        "    () => { $crate::FROM_B };\n"
        "}\n"
        "#[macro_export]\n"
        "macro_rules! wrap_b {\n"
        "    ($x:expr) => { ($crate::helper!(), $x) };\n"
        "}\n";

    static const char *root_src =
        "macro_rules! helper {\n"
        "    () => { crate::FROM_ROOT };\n"
        "}\n"
        "fn check() -> ((u64, (u64, u64)), u64) {\n"
        "    (ext_a::outer_a!(), helper!())\n"
        "}\n";

    MbArena arena;
    MbMacroEnv env;
    MbTokenList a_raw, b_raw, r_raw, r_out;

    mb_arena_init(&arena, 16384u);
    mb_macro_env_init(&env);
    memset(&a_raw, 0, sizeof(a_raw));
    memset(&b_raw, 0, sizeof(b_raw));
    memset(&r_raw, 0, sizeof(r_raw));
    memset(&r_out, 0, sizeof(r_out));

    mb_macro_env_set_current_crate(&env, mb_str_from_cstr("ext_a"));
    CHECK(mb_lex_all(&arena, "ext_a.rs", ext_a_src, strlen(ext_a_src), &a_raw, stderr));
    mb_prescan_macros(&arena, "ext_a.rs", &a_raw, &env);

    mb_macro_env_set_current_crate(&env, mb_str_from_cstr("ext_b"));
    CHECK(mb_lex_all(&arena, "ext_b.rs", ext_b_src, strlen(ext_b_src), &b_raw, stderr));
    mb_prescan_macros(&arena, "ext_b.rs", &b_raw, &env);

    mb_macro_env_set_current_crate(&env, mb_str_empty());
    CHECK(mb_lex_all(&arena, "root.rs", root_src, strlen(root_src), &r_raw, stderr));
    mb_prescan_macros(&arena, "root.rs", &r_raw, &env);
    CHECK(mb_expand_macros(&arena, "root.rs", &r_raw, &r_out, &env, stderr));

    /* All three same-named `helper!` macros resolve to their own defining crates cleanly. */
    CHECK(toklist_contains_pair(&r_out, MB_TOK_IDENT, "ext_a", MB_TOK_COLONCOLON, "::", MB_TOK_IDENT, "FROM_A"));
    CHECK(toklist_contains_pair(&r_out, MB_TOK_IDENT, "ext_a", MB_TOK_COLONCOLON, "::", MB_TOK_IDENT, "TAG_A"));
    CHECK(toklist_contains_pair(&r_out, MB_TOK_IDENT, "ext_b", MB_TOK_COLONCOLON, "::", MB_TOK_IDENT, "FROM_B"));
    CHECK(toklist_contains_pair(&r_out, MB_TOK_KW_CRATE, "crate", MB_TOK_COLONCOLON, "::", MB_TOK_IDENT, "FROM_ROOT"));

    mb_macro_env_free(&env);
    mb_arena_free_all(&arena);
}

static void test_macro_alias_and_repetition_hygiene(void) {
    static const char *ext_src =
        "#[macro_export]\n"
        "macro_rules! rep_items {\n"
        "    ($($v:expr),+) => { ($($crate::wrap($v)),+) };\n"
        "}\n";

    static const char *root_src =
        "use ext_rep::rep_items as my_rep;\n"
        "fn f() -> (u64, u64) { my_rep!(1u64, 2u64) }\n";

    MbArena arena;
    MbMacroEnv env;
    MbTokenList e_raw, r_raw, r_out;
    size_t i;
    size_t matches = 0u;

    mb_arena_init(&arena, 16384u);
    mb_macro_env_init(&env);
    memset(&e_raw, 0, sizeof(e_raw));
    memset(&r_raw, 0, sizeof(r_raw));
    memset(&r_out, 0, sizeof(r_out));

    mb_macro_env_set_current_crate(&env, mb_str_from_cstr("ext_rep"));
    CHECK(mb_lex_all(&arena, "ext_rep.rs", ext_src, strlen(ext_src), &e_raw, stderr));
    mb_prescan_macros(&arena, "ext_rep.rs", &e_raw, &env);

    mb_macro_env_set_current_crate(&env, mb_str_empty());
    CHECK(mb_lex_all(&arena, "root.rs", root_src, strlen(root_src), &r_raw, stderr));
    mb_prescan_macros(&arena, "root.rs", &r_raw, &env);
    CHECK(mb_expand_macros(&arena, "root.rs", &r_raw, &r_out, &env, stderr));

    for (i = 0u; i + 2u < r_out.len; i += 1u) {
        if (r_out.items[i].kind == MB_TOK_IDENT && mb_str_eq_cstr(r_out.items[i].text, "ext_rep") &&
            r_out.items[i + 1u].kind == MB_TOK_COLONCOLON &&
            r_out.items[i + 2u].kind == MB_TOK_IDENT && mb_str_eq_cstr(r_out.items[i + 2u].text, "wrap")) {
            matches += 1u;
        }
    }
    CHECK(matches == 2u);

    mb_macro_env_free(&env);
    mb_arena_free_all(&arena);
}

static void test_e2e_extern_macro_resolve_and_emit_c99(void) {
    static const char *ext_src =
        "pub struct UnmanagedSoa<T> {\n"
        "    pub val: T,\n"
        "}\n"
        "impl<T> UnmanagedSoa<T> {\n"
        "    pub fn new(val: T) -> Self {\n"
        "        UnmanagedSoa { val }\n"
        "    }\n"
        "}\n"
        "#[macro_export]\n"
        "macro_rules! soa_ctor {\n"
        "    ($v:expr) => { $crate::UnmanagedSoa::new($v) };\n"
        "}\n"
        "#[macro_export]\n"
        "macro_rules! define_soa {\n"
        "    ($Name:ident, $T:ty) => {\n"
        "        pub struct $Name {\n"
        "            pub raw: $crate::UnmanagedSoa<$T>,\n"
        "        }\n"
        "        impl $Name {\n"
        "            pub fn make(v: $T) -> Self {\n"
        "                $Name { raw: $crate::soa_ctor!(v) }\n"
        "            }\n"
        "        }\n"
        "    };\n"
        "}\n"
        "define_soa!(InternalSoa, u32);\n";

    static const char *root_src =
        "define_soa!(DownstreamSoa, u64);\n"
        "fn main() {\n"
        "    let s = DownstreamSoa::make(42u64);\n"
        "    let i = ext_own::InternalSoa::make(7u32);\n"
        "    assert!(s.raw.val == 42u64);\n"
        "    assert!(i.raw.val == 7u32);\n"
        "}\n";

    MbArena arena;
    MbMacroEnv env;
    MbTokenList e_raw, e_toks, r_raw, r_toks;
    MbModule emod, rmod;
    MbItem *em_item;
    MbItem **merged;
    MbResolvedProgram prog;
    MbStrBuf out_c;

    mb_arena_init(&arena, 65536u);
    mb_macro_env_init(&env);
    mb_strbuf_init(&out_c);
    memset(&e_raw, 0, sizeof(e_raw));
    memset(&e_toks, 0, sizeof(e_toks));
    memset(&r_raw, 0, sizeof(r_raw));
    memset(&r_toks, 0, sizeof(r_toks));
    memset(&emod, 0, sizeof(emod));
    memset(&rmod, 0, sizeof(rmod));
    memset(&prog, 0, sizeof(prog));

    mb_macro_env_set_current_crate(&env, mb_str_from_cstr("ext_own"));
    CHECK(mb_lex_all(&arena, "ext_own.rs", ext_src, strlen(ext_src), &e_raw, stderr));
    mb_prescan_macros(&arena, "ext_own.rs", &e_raw, &env);
    CHECK(mb_expand_macros(&arena, "ext_own.rs", &e_raw, &e_toks, &env, stderr));
    CHECK(mb_parse_module(&arena, "ext_own.rs", &e_toks, &env, &emod, stderr));

    em_item = (MbItem *)mb_arena_alloc(&arena, sizeof(MbItem), 8u);
    em_item->kind = MB_ITEM_MOD;
    em_item->is_pub = true;
    em_item->is_extern_crate = true;
    em_item->name = mb_str_from_cstr("ext_own");
    em_item->mod_items = emod.items;
    em_item->mod_item_count = emod.item_count;

    mb_macro_env_set_current_crate(&env, mb_str_empty());
    CHECK(mb_lex_all(&arena, "root.rs", root_src, strlen(root_src), &r_raw, stderr));
    mb_prescan_macros(&arena, "root.rs", &r_raw, &env);
    CHECK(mb_expand_macros(&arena, "root.rs", &r_raw, &r_toks, &env, stderr));
    CHECK(mb_parse_module(&arena, "root.rs", &r_toks, &env, &rmod, stderr));

    merged = (MbItem **)mb_arena_alloc_array(&arena, 1u + rmod.item_count, sizeof(MbItem *), 8u);
    merged[0] = em_item;
    if (rmod.item_count > 0u) {
        memcpy(merged + 1u, rmod.items, rmod.item_count * sizeof(MbItem *));
    }
    rmod.items = merged;
    rmod.item_count = 1u + rmod.item_count;

    CHECK(mb_resolve_module(&arena, &rmod, &prog, stderr));
    CHECK(mb_emit_c99(&arena, &prog, "mblaze_rt.h", false, false, NULL, &out_c, stderr));
    CHECK(out_c.len > 0u);

    mb_strbuf_free(&out_c);
    mb_macro_env_free(&env);
    mb_arena_free_all(&arena);
}

int main(void) {
    (void)printf("=== mblaze macro $crate hygiene regression tests ===\n");
    RUN_TEST(test_extern_dollar_crate_token_expansion);
    RUN_TEST(test_nested_cross_crate_dollar_crate_hygiene);
    RUN_TEST(test_macro_alias_and_repetition_hygiene);
    RUN_TEST(test_e2e_extern_macro_resolve_and_emit_c99);
    (void)printf("PASS: %u tests, %u assertions\n", g_tests_run, g_assertions);
    return 0;
}
