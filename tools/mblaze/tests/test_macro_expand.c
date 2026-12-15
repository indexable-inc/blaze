#include "macro_expand.h"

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

static bool contains_substr(const char *haystack, const char *needle) {
    if (haystack == NULL || needle == NULL) {
        return false;
    }
    return strstr(haystack, needle) != NULL;
}

/* Verify that `stream` contains the exact lexed token sequence of `snippet`. */
static bool stream_contains_tokens(const MbTokStream *stream, const char *snippet) {
    MbTokStream pat;
    MbMeError err;
    size_t i, j;
    bool found = false;

    mb_tok_stream_init(&pat);
    if (!mb_tok_stream_lex(snippet, strlen(snippet), &pat, &err)) {
        (void)fprintf(stderr, "INTERNAL: failed to lex expected snippet `%s`: %s\n",
                      snippet, err.message);
        mb_tok_stream_free(&pat);
        return false;
    }
    if (pat.len == 0u) {
        mb_tok_stream_free(&pat);
        return true;
    }
    if (pat.len <= stream->len) {
        for (i = 0u; i <= stream->len - pat.len; i += 1u) {
            bool match = true;
            for (j = 0u; j < pat.len; j += 1u) {
                if (stream->items[i + j].kind != pat.items[j].kind ||
                    stream->items[i + j].text_len != pat.items[j].text_len ||
                    memcmp(stream->items[i + j].text, pat.items[j].text, pat.items[j].text_len) != 0) {
                    match = false;
                    break;
                }
            }
            if (match) {
                found = true;
                break;
            }
        }
    }
    mb_tok_stream_free(&pat);
    return found;
}

#define CHECK_TOKS(stream_ptr, snippet) do {                                    \
    g_assertions += 1u;                                                         \
    if (!stream_contains_tokens((stream_ptr), (snippet))) {                     \
        char *dbg = NULL;                                                       \
        (void)mb_tok_stream_format((stream_ptr), &dbg, NULL);                   \
        (void)fprintf(stderr, "FAIL %s:%d: expected tokens `%s`\n  got: %s\n",  \
                      __FILE__, __LINE__, (snippet), dbg != NULL ? dbg : "");   \
        free(dbg);                                                              \
        exit(1);                                                                \
    }                                                                           \
} while (0)

/* Verify format -> re-lex produces the exact same token kinds & spellings. */
static void check_format_relex_roundtrip(const MbTokStream *stream) {
    char *fmt = NULL;
    size_t fmt_len = 0u;
    MbTokStream relex;
    MbMeError err;
    size_t i;

    CHECK(mb_tok_stream_format(stream, &fmt, &fmt_len));
    mb_tok_stream_init(&relex);
    CHECK(mb_tok_stream_lex(fmt, fmt_len, &relex, &err));
    CHECK(relex.len == stream->len);
    for (i = 0u; i < stream->len; i += 1u) {
        CHECK(relex.items[i].kind == stream->items[i].kind);
        CHECK(relex.items[i].text_len == stream->items[i].text_len);
        if (stream->items[i].text_len > 0u) {
            CHECK(memcmp(relex.items[i].text, stream->items[i].text, stream->items[i].text_len) == 0);
        }
    }
    mb_tok_stream_free(&relex);
    free(fmt);
}

/* =========================================================================
 * 1. Token-tree representation, delimiter linking, and MbTokenList bridge
 * ========================================================================= */

static void test_token_tree_and_stream_roundtrip(void) {
    const char *src =
        "/// Outer doc\n"
        "pub fn demo<'a>(x: &'a [u8]) -> &'static str {\n"
        "    let raw = r#\"hello \"world\"\"#;\n"
        "    let bytes = b\"\\x00abc\";\n"
        "    let flt = 3.14f64;\n"
        "    let r = 0..10;\n"
        "    raw\n"
        "}\n";
    MbTokStream s1, s2;
    MbTokenTree root;
    MbMeError err;
    char *fmt1 = NULL;
    char *fmt2 = NULL;

    mb_tok_stream_init(&s1);
    CHECK(mb_tok_stream_lex(src, strlen(src), &s1, &err));
    CHECK(s1.len > 20u);
    /* Verify doc comment desugared to #[doc = " Outer doc"] */
    CHECK(s1.items[0].kind == MB_TOK_HASH);
    CHECK(s1.items[1].kind == MB_TOK_LBRACKET);
    CHECK(s1.items[1].match_idx == 5u);
    CHECK(strcmp(s1.items[2].text, "doc") == 0);
    CHECK(s1.items[4].kind == MB_TOK_STRING);
    CHECK(strcmp(s1.items[4].str_val, " Outer doc") == 0);

    CHECK(mb_tok_stream_format(&s1, &fmt1, NULL));
    CHECK(mb_tt_from_stream(&s1, &root, &err));

    /* Free s1 BEFORE converting root back to verify MbTokenTree self-owns strings! */
    mb_tok_stream_free(&s1);

    CHECK(mb_tt_to_stream(&root, &s2, &err));
    mb_tt_free(&root);

    CHECK(mb_tok_stream_format(&s2, &fmt2, NULL));
    CHECK(strcmp(fmt1, fmt2) == 0);
    check_format_relex_roundtrip(&s2);

    /* Expand through mb_me_expand_tree */
    {
        MbMacroExpander me;
        MbTokenTree in_tt, out_tt;
        MbTokStream back;
        char *fmt3 = NULL;

        mb_me_init(&me);
        CHECK(mb_tt_from_stream(&s2, &in_tt, &err));
        CHECK(mb_me_expand_tree(&me, &in_tt, &out_tt));
        mb_tt_free(&in_tt);
        mb_me_free(&me);

        /* out_tt remains valid even after me and in_tt are freed */
        CHECK(mb_tt_to_stream(&out_tt, &back, &err));
        mb_tt_free(&out_tt);
        CHECK(mb_tok_stream_format(&back, &fmt3, NULL));
        CHECK(strcmp(fmt1, fmt3) == 0);
        free(fmt3);
        mb_tok_stream_free(&back);
    }

    free(fmt1);
    free(fmt2);
    mb_tok_stream_free(&s2);
}

static void test_token_list_bridge_and_unbalanced_errors(void) {
    MbToken toks[5];
    MbTokenList list;
    MbTokStream stream;
    MbMeError err;

    memset(toks, 0, sizeof(toks));
    toks[0].kind = MB_TOK_IDENT;  toks[0].text.ptr = "foo"; toks[0].text.len = 3u;
    toks[1].kind = MB_TOK_LPAREN; toks[1].text.ptr = "(";   toks[1].text.len = 1u;
    toks[2].kind = MB_TOK_INT;    toks[2].text.ptr = "42";  toks[2].text.len = 2u;
    toks[3].kind = MB_TOK_RPAREN; toks[3].text.ptr = ")";   toks[3].text.len = 1u;
    toks[4].kind = MB_TOK_EOF;    toks[4].text.ptr = "";    toks[4].text.len = 0u;
    list.items = toks;
    list.len = 5u;

    CHECK(mb_tok_stream_from_token_list(&list, &stream, &err));
    CHECK(stream.len == 4u);
    CHECK(stream.items[1].match_idx == 3u);
    CHECK(stream.items[3].match_idx == 1u);
    mb_tok_stream_free(&stream);

    /* Unbalanced delimiter cases */
    CHECK(!mb_tok_stream_lex("fn f(x: u32] {}", 15u, &stream, &err));
    CHECK(err.kind == MB_ME_ERR_UNBALANCED_DELIM);

    CHECK(!mb_tok_stream_lex("fn f(x: u32 {", 13u, &stream, &err));
    CHECK(err.kind == MB_ME_ERR_UNBALANCED_DELIM);

    CHECK(!mb_tok_stream_lex("fn f() )", 8u, &stream, &err));
    CHECK(err.kind == MB_ME_ERR_UNBALANCED_DELIM);
}

/* =========================================================================
 * 2. All 14 Fragment Specifiers
 * ========================================================================= */

static void test_all_14_fragment_specifiers(void) {
    MbMacroExpander me;
    MbTokStream out;
    const char *src =
        "macro_rules! test_frags {\n"
        "    (ident: $i:ident) => { $i };\n"
        "    (ty: $t:ty) => { let _: $t; };\n"
        "    (expr: $e:expr) => { ($e) };\n"
        "    (pat: $p:pat) => { match x { $p => 1, _ => 0 } };\n"
        "    (pat_param: $($p:pat_param)|+) => { match x { $($p)|+ => true, _ => false } };\n"
        "    (stmt: $($s:stmt;)+) => { { $($s;)+ } };\n"
        "    (block: $b:block) => { $b };\n"
        "    (item: $it:item) => { $it };\n"
        "    (lit: $l:literal) => { $l };\n"
        "    (tt: $t:tt) => { $t };\n"
        "    (vis: $v:vis struct $n:ident) => { $v struct $n; };\n"
        "    (meta: #[$m:meta]) => { #[$m] struct S; };\n"
        "    (path: $p:path) => { $p::new() };\n"
        "    (lt: $lt:lifetime) => { &$lt str };\n"
        "}\n"
        "test_frags!(ident: my_var);\n"
        "test_frags!(ty: Option<Vec<&'a mut [u8; 4]>>);\n"
        "test_frags!(ty: &&Arena<'_>);\n"
        "test_frags!(ty: fn(u32, *const u8) -> !);\n"
        "test_frags!(ty: dyn Iterator<Item = u32> + Send);\n"
        "test_frags!(expr: if a > 0 { a + b * 2 } else { -1 });\n"
        "test_frags!(pat: Some(1..=5) | None);\n"
        "test_frags!(pat_param: Foo::A | Foo::B(_) | Foo::C { x: 1 });\n"
        "test_frags!(stmt: let a: u32 = 1; a + 2;);\n"
        "test_frags!(block: 'lbl: { break 'lbl 9; });\n"
        "test_frags!(item: #[inline] pub(crate) const fn k() -> u32 { 7 });\n"
        "test_frags!(lit: -42);\n"
        "test_frags!(lit: 3.14f64);\n"
        "test_frags!(tt: (a, [b, c]));\n"
        "test_frags!(vis: pub(crate) struct VisA);\n"
        "test_frags!(vis: struct VisPriv);\n"
        "test_frags!(meta: #[derive(Clone, Copy)]);\n"
        "test_frags!(path: ::core::vec::Vec<u32>);\n"
        "test_frags!(lt: 'static);\n";

    mb_me_init(&me);
    mb_tok_stream_init(&out);
    CHECK(mb_me_expand_source(&me, src, strlen(src), &out));
    check_format_relex_roundtrip(&out);

    CHECK_TOKS(&out, "my_var;");
    CHECK_TOKS(&out, "let _: Option<Vec<&'a mut [u8; 4]>>;");
    CHECK_TOKS(&out, "let _: &&Arena<'_>;");
    CHECK_TOKS(&out, "let _: fn(u32, *const u8) -> !;");
    CHECK_TOKS(&out, "let _: dyn Iterator<Item = u32> + Send;");
    CHECK_TOKS(&out, "(if a > 0 { a + b * 2 } else { -1 });");
    CHECK_TOKS(&out, "match x { Some(1..=5) | None => 1, _ => 0 };");
    CHECK_TOKS(&out, "match x { Foo::A | Foo::B(_) | Foo::C { x: 1 } => true, _ => false };");
    CHECK_TOKS(&out, "{ let a: u32 = 1; a + 2; };");
    CHECK_TOKS(&out, "'lbl: { break 'lbl 9; };");
    CHECK_TOKS(&out, "#[inline] pub(crate) const fn k() -> u32 { 7 };");
    CHECK_TOKS(&out, "-42;");
    CHECK_TOKS(&out, "3.14f64;");
    CHECK_TOKS(&out, "(a, [b, c]);");
    CHECK_TOKS(&out, "pub(crate) struct VisA;");
    CHECK_TOKS(&out, "struct VisPriv;");
    CHECK_TOKS(&out, "#[derive(Clone, Copy)] struct S;");
    CHECK_TOKS(&out, "::core::vec::Vec<u32>::new();");
    CHECK_TOKS(&out, "&'static str;");

    mb_tok_stream_free(&out);
    mb_me_free(&me);
}

static void test_ident_rejects_underscore_and_number(void) {
    MbMacroExpander me;
    MbTokStream out;
    const char *src1 =
        "macro_rules! only_id { ($x:ident) => { $x }; }\n"
        "only_id!(_);\n";
    const char *src2 =
        "macro_rules! only_id { ($x:ident) => { $x }; }\n"
        "only_id!(123);\n";

    mb_me_init(&me);
    mb_tok_stream_init(&out);
    CHECK(!mb_me_expand_source(&me, src1, strlen(src1), &out));
    CHECK(mb_me_last_error(&me)->kind == MB_ME_ERR_NO_MATCHING_ARM);
    mb_tok_stream_free(&out);

    CHECK(!mb_me_expand_source(&me, src2, strlen(src2), &out));
    CHECK(mb_me_last_error(&me)->kind == MB_ME_ERR_NO_MATCHING_ARM);
    mb_tok_stream_free(&out);
    mb_me_free(&me);
}

/* =========================================================================
 * 3. Repetitions, Arbitrary Separators, Nested Repetitions, Lockstep, $$
 * ========================================================================= */

static void test_repetitions_separators_and_backtracking(void) {
    MbMacroExpander me;
    MbTokStream out;
    const char *src =
        "macro_rules! seps {\n"
        "    (semi: $($a:expr);+ $(;)?) => { [$($a),+] };\n"
        "    (plus: $($a:ident)+) => { ($($a),+) };\n"
        "    (arrow: $($k:ident => $v:expr),* $(,)?) => { [$(($k, $v)),*] };\n"
        "    (split: $($head:tt)* => $tail:expr) => { ($($head)* , $tail) };\n"
        "}\n"
        "seps!(semi: 1; 2; 3;);\n"
        "seps!(plus: x y z);\n"
        "seps!(arrow: a => 10, b => 20,);\n"
        "seps!(arrow: );\n"
        "seps!(split: 1 + 2 => 99);\n";

    mb_me_init(&me);
    mb_tok_stream_init(&out);
    CHECK(mb_me_expand_source(&me, src, strlen(src), &out));
    check_format_relex_roundtrip(&out);

    CHECK_TOKS(&out, "[1, 2, 3];");
    CHECK_TOKS(&out, "(x, y, z);");
    CHECK_TOKS(&out, "[(a, 10), (b, 20)];");
    CHECK_TOKS(&out, "[];");
    CHECK_TOKS(&out, "(1 + 2, 99);");

    mb_tok_stream_free(&out);
    mb_me_free(&me);
}

static void test_lockstep_mismatch_and_macro_generating_macro(void) {
    MbMacroExpander me;
    MbTokStream out;

    /* Lockstep length mismatch must return MB_ME_ERR_LOCKSTEP_MISMATCH */
    const char *bad_lockstep =
        "macro_rules! pair {\n"
        "    ([$($a:ident),*] [$($b:ident),*]) => { $(($a, $b)),* };\n"
        "}\n"
        "pair!([x, y] [z]);\n";

    mb_me_init(&me);
    mb_tok_stream_init(&out);
    CHECK(!mb_me_expand_source(&me, bad_lockstep, strlen(bad_lockstep), &out));
    CHECK(mb_me_last_error(&me)->kind == MB_ME_ERR_LOCKSTEP_MISMATCH);
    mb_tok_stream_free(&out);

    /* $$ escaping for macro-generating macros */
    {
        const char *gen_src =
            "macro_rules! make_adder {\n"
            "    ($name:ident, $k:expr) => {\n"
            "        macro_rules! $name {\n"
            "            ($$x:expr) => { ($$x) + $k };\n"
            "        }\n"
            "    };\n"
            "}\n"
            "make_adder!(add_ten, 10);\n"
            "let r = add_ten!(32);\n";
        CHECK(mb_me_expand_source(&me, gen_src, strlen(gen_src), &out));
        CHECK_TOKS(&out, "let r = (32) + 10;");
        mb_tok_stream_free(&out);
    }

    mb_me_free(&me);
}

/* =========================================================================
 * 4. Real Blaze Crate Macro Idioms
 *    (packed_flags!, ids!, narrow_index!, enum_from!, lint_bits!, vec_in!,
 *     opcodes!, wire_enum!, with_soa_cols!)
 * ========================================================================= */

static void test_blaze_packed_flags_and_crate_resolution(void) {
    MbMacroExpander me;
    MbTokStream out;

    /* Real packed_flags! + helpers lifted from crates/blaze-std/src/view.rs */
    const char *blaze_std_defs =
        "#[macro_export]\n"
        "macro_rules! packed_flags {\n"
        "    (\n"
        "        $(#[$meta:meta])*\n"
        "        $vis:vis struct $name:ident : $repr:ty {\n"
        "            $( $(#[$fmeta:meta])* $flag:ident ),+ $(,)?\n"
        "        }\n"
        "    ) => {\n"
        "        $(#[$meta])*\n"
        "        #[repr(transparent)]\n"
        "        $vis struct $name($repr);\n"
        "        impl $name {\n"
        "            pub const EMPTY: Self = Self(0);\n"
        "            $crate::__packed_flags_auto_consts!($repr, 0u32, $( $(#[$fmeta])* $flag ),+);\n"
        "            pub const ALL: Self = Self(0 $( | Self::$flag.0 )+);\n"
        "            $crate::__packed_flags_methods!($repr);\n"
        "        }\n"
        "    };\n"
        "    (\n"
        "        $(#[$meta:meta])*\n"
        "        $vis:vis struct $name:ident : $repr:ty {\n"
        "            $( $(#[$fmeta:meta])* $flag:ident = $val:expr ),+ $(,)?\n"
        "        }\n"
        "    ) => {\n"
        "        $(#[$meta])*\n"
        "        #[repr(transparent)]\n"
        "        $vis struct $name($repr);\n"
        "        impl $name {\n"
        "            pub const EMPTY: Self = Self(0);\n"
        "            $(\n"
        "                $(#[$fmeta])*\n"
        "                pub const $flag: Self = Self($val);\n"
        "            )+\n"
        "            pub const ALL: Self = Self(0 $( | Self::$flag.0 )+);\n"
        "            $crate::__packed_flags_methods!($repr);\n"
        "        }\n"
        "    };\n"
        "}\n"
        "#[macro_export]\n"
        "macro_rules! soa_bitflags {\n"
        "    ($($tt:tt)*) => { $crate::packed_flags!($($tt)*); };\n"
        "}\n"
        "#[doc(hidden)]\n"
        "#[macro_export]\n"
        "macro_rules! __packed_flags_auto_consts {\n"
        "    ($repr:ty, $shift:expr, $(#[$fmeta:meta])* $flag:ident) => {\n"
        "        $(#[$fmeta])*\n"
        "        pub const $flag: Self = { let one: $repr = 1; Self(one << ($shift)) };\n"
        "    };\n"
        "    ($repr:ty, $shift:expr, $(#[$fmeta:meta])* $flag:ident, $($rest:tt)+) => {\n"
        "        $(#[$fmeta])*\n"
        "        pub const $flag: Self = { let one: $repr = 1; Self(one << ($shift)) };\n"
        "        $crate::__packed_flags_auto_consts!($repr, ($shift) + 1u32, $($rest)+);\n"
        "    };\n"
        "}\n"
        "#[macro_export]\n"
        "macro_rules! __packed_flags_methods {\n"
        "    ($repr:ty) => {\n"
        "        pub const fn from_bits(bits: $repr) -> Self { Self(bits) }\n"
        "        pub const fn bits(self) -> $repr { self.0 }\n"
        "    };\n"
        "}\n"
        "macro_rules! private_only_helper {\n"
        "    () => { 123 };\n"
        "}\n";

    const char *user_crate_src =
        "blaze_std::soa_bitflags! {\n"
        "    /// Auto-numbered pass flags\n"
        "    pub(crate) struct AutoFlags: u8 {\n"
        "        /// First bit\n"
        "        READ,\n"
        "        WRITE,\n"
        "        EXEC,\n"
        "    }\n"
        "}\n"
        "blaze_std::packed_flags! {\n"
        "    pub struct PassFlags: u16 {\n"
        "        CONST_FOLD = 1 << 0,\n"
        "        DCE = 1 << 1,\n"
        "        BOTH = (1 << 0) | (1 << 1),\n"
        "    }\n"
        "}\n";

    mb_me_init(&me);
    CHECK(mb_me_register_source(&me, "blaze_std", blaze_std_defs, strlen(blaze_std_defs)));
    CHECK(mb_me_has_exported_macro(&me, "blaze_std", "packed_flags"));
    CHECK(mb_me_has_exported_macro(&me, "blaze_std", "soa_bitflags"));
    CHECK(!mb_me_has_exported_macro(&me, "blaze_std", "private_only_helper"));

    mb_me_set_crate_name(&me, "my_compiler");
    mb_tok_stream_init(&out);
    CHECK(mb_me_expand_source(&me, user_crate_src, strlen(user_crate_src), &out));
    check_format_relex_roundtrip(&out);

    /* Check auto-numbered arm expansion via recursive $crate::__packed_flags_auto_consts! */
    CHECK_TOKS(&out, "pub(crate) struct AutoFlags(u8);");
    CHECK_TOKS(&out, "pub const READ: Self = { let one: u8 = 1; Self(one << (0u32)) };");
    CHECK_TOKS(&out, "pub const WRITE: Self = { let one: u8 = 1; Self(one << ((0u32) + 1u32)) };");
    CHECK_TOKS(&out, "pub const EXEC: Self = { let one: u8 = 1; Self(one << (((0u32) + 1u32) + 1u32)) };");
    CHECK_TOKS(&out, "pub const ALL: Self = Self(0 | Self::READ.0 | Self::WRITE.0 | Self::EXEC.0);");
    CHECK_TOKS(&out, "pub const fn from_bits(bits: u8) -> Self { Self(bits) }");

    /* Check explicit-value arm expansion */
    CHECK_TOKS(&out, "pub struct PassFlags(u16);");
    CHECK_TOKS(&out, "pub const CONST_FOLD: Self = Self(1 << 0);");
    CHECK_TOKS(&out, "pub const BOTH: Self = Self((1 << 0) | (1 << 1));");
    CHECK_TOKS(&out, "pub const ALL: Self = Self(0 | Self::CONST_FOLD.0 | Self::DCE.0 | Self::BOTH.0);");
    mb_tok_stream_free(&out);

    /* Non-exported macro must NOT be callable across crate boundary in strict mode */
    mb_me_set_error_on_unknown_macro(&me, true);
    CHECK(!mb_me_expand_source(&me, "blaze_std::private_only_helper!()", 33u, &out));
    CHECK(mb_me_last_error(&me)->kind == MB_ME_ERR_UNKNOWN_MACRO);
    mb_tok_stream_free(&out);

    mb_me_free(&me);
}

static void test_blaze_ids_enum_dispatch_and_vec_in(void) {
    MbMacroExpander me;
    MbTokStream out;

    const char *blaze_own_defs =
        "#[macro_export]\n"
        "macro_rules! vec_in {\n"
        "    ($alloc:expr $(;)?) => { $crate::Vec::new_in($alloc) };\n"
        "    ($alloc:expr; $value:expr; $n:expr) => { $crate::Vec::from_elem_in($value, $n, $alloc) };\n"
        "    ($alloc:expr; $($value:expr),* $(,)?) => { $crate::Vec::from_array_in([$($value),*], $alloc) };\n"
        "}\n"
        "#[macro_export]\n"
        "macro_rules! enum_from {\n"
        "    ($name:ident { $($variant:ident($ty:ty)),+ $(,)? }) => {\n"
        "        $(\n"
        "            impl ::core::convert::From<$ty> for $name {\n"
        "                fn from(v: $ty) -> Self { Self::$variant(v) }\n"
        "            }\n"
        "        )+\n"
        "    };\n"
        "    (<$lt:lifetime, $t:ident : $tb:path> $name:ident<$ga:lifetime, $gt:ident> {\n"
        "        $($variant:ident($ty:ty)),+ $(,)?\n"
        "    }) => {\n"
        "        $(\n"
        "            impl<$lt, $t: $tb> ::core::convert::From<$ty> for $name<$ga, $gt> {\n"
        "                fn from(v: $ty) -> Self { Self::$variant(v) }\n"
        "            }\n"
        "        )+\n"
        "    };\n"
        "}\n";

    const char *src =
        /* Newtype IDs from crates/blaze-typeck/src/typed_body/mod.rs */
        "macro_rules! ids {\n"
        "    ($($name:ident),* $(,)?) => {\n"
        "        $(\n"
        "            #[repr(transparent)]\n"
        "            pub struct $name(pub u32);\n"
        "            impl $name { pub const fn index(self) -> usize { self.0 as usize } }\n"
        "        )*\n"
        "    };\n"
        "}\n"
        "ids!(AirTy, ItemId, Local, Block);\n"
        /* Enum dispatch from crates/blaze-typeck/src/rules/dispatch.rs */
        "macro_rules! lint_bits {\n"
        "    ($($bit:ident => $name:literal),+ $(,)?) => {\n"
        "        #[repr(u8)]\n"
        "        pub(super) enum Rule { $($bit),+ }\n"
        "        impl Rule {\n"
        "            const ALL: &[Self] = &[$(Self::$bit),+];\n"
        "            const fn id(self) -> LintId {\n"
        "                match self { $(Self::$bit => LintId::named($name)),+ }\n"
        "            }\n"
        "        }\n"
        "    };\n"
        "}\n"
        "lint_bits! { EqOp => \"clippy::eq_op\", LenZero => \"clippy::len_zero\", }\n"
        /* narrow_index! from crates/blaze-ids/src/bits.rs */
        "macro_rules! narrow_index {\n"
        "    ($($int:ty),*) => {$(\n"
        "        impl BitIndex for $int {\n"
        "            fn from_bit(bit: usize) -> $int {\n"
        "                match <$int>::try_from(bit) {\n"
        "                    Ok(it) => it,\n"
        "                    Err(_) => panic!(\"bit {bit} of {}\", stringify!($int)),\n"
        "                }\n"
        "            }\n"
        "        }\n"
        "    )*};\n"
        "}\n"
        "narrow_index!(u8, u16);\n"
        "blaze_own::enum_from!(AppErr { Io(IoErr), Parse(ParseErr) });\n"
        "blaze_own::enum_from!(<'a, T: ::core::marker::Copy> GenErr<'a, T> { Ref(&'a str), Val(T) });\n"
        "let v0 = blaze_own::vec_in![alloc];\n"
        "let v1 = blaze_own::vec_in![alloc; 0u8; 16];\n"
        "let v2 = blaze_own::vec_in![alloc; 1, 2, 3,];\n";

    mb_me_init(&me);
    CHECK(mb_me_register_source(&me, "blaze_own", blaze_own_defs, strlen(blaze_own_defs)));
    mb_me_set_crate_name(&me, "blaze_typeck");
    mb_tok_stream_init(&out);
    CHECK(mb_me_expand_source(&me, src, strlen(src), &out));
    check_format_relex_roundtrip(&out);

    CHECK_TOKS(&out, "pub struct AirTy(pub u32);");
    CHECK_TOKS(&out, "pub struct Block(pub u32);");
    CHECK_TOKS(&out, "Self::EqOp => LintId::named(\"clippy::eq_op\")");
    CHECK_TOKS(&out, "Self::LenZero => LintId::named(\"clippy::len_zero\")");
    /* Verify narrow_index! expanded inner stringify! AND panic! -> format_args! */
    CHECK_TOKS(&out, "::core::panicking::panic_fmt(::core::fmt::Arguments::new_v1("
                     "&[\"bit \", \" of \", \"\"], "
                     "&[::core::fmt::ArgumentV1::new_display(&(bit)), "
                     "::core::fmt::ArgumentV1::new_display(&(\"u8\"))]))");
    CHECK_TOKS(&out, "::core::fmt::ArgumentV1::new_display(&(\"u16\"))");
    CHECK_TOKS(&out, "impl ::core::convert::From<IoErr> for AppErr");
    CHECK_TOKS(&out, "impl<'a, T: ::core::marker::Copy> ::core::convert::From<&'a str> for GenErr<'a, T>");
    CHECK_TOKS(&out, "let v0 = blaze_own::Vec::new_in(alloc);");
    CHECK_TOKS(&out, "let v1 = blaze_own::Vec::from_elem_in(0u8, 16, alloc);");
    CHECK_TOKS(&out, "let v2 = blaze_own::Vec::from_array_in([1, 2, 3], alloc);");

    mb_tok_stream_free(&out);
    mb_me_free(&me);
}

static void test_blaze_wire_enum_and_opcodes_3level_nested_reps(void) {
    MbMacroExpander me;
    MbTokStream out;

    /* opcodes! and wire_enum! from blaze-typeck/src/typed_body/{record,mod}.rs */
    const char *src =
        "macro_rules! opcodes {\n"
        "    ($($op:ident,)*) => {\n"
        "        enum Op { $($op,)* }\n"
        "        impl Op {\n"
        "            fn from_byte(byte: u8) -> Option<Self> {\n"
        "                $(if byte == Self::$op as u8 { return Some(Self::$op); })*\n"
        "                None\n"
        "            }\n"
        "        }\n"
        "    };\n"
        "}\n"
        "opcodes! { Nop, Const, Param, }\n"
        /* Also exercise an optional literal inside a repeated discriminant list. */
        "macro_rules! tags {\n"
        "    ($($op:ident $(= $value:literal)?,)*) => {\n"
        "        pub enum Tag { $($op $(= $value)?,)* }\n"
        "    };\n"
        "}\n"
        "tags! { Nop, Const, LoadPlace = 0x80, StorePlace, }\n"
        "macro_rules! wire_enum {\n"
        "    ($(#[$meta:meta])* pub enum $name:ident {\n"
        "        $($variant:ident $(($($arg:ident: $arg_ty:ty),+))?\n"
        "            $({$($field:ident: $ty:ty),* $(,)?})? = $tag:literal),* $(,)?\n"
        "    }) => {\n"
        "        $(#[$meta])*\n"
        "        pub enum $name {\n"
        "            $($variant $(($($arg_ty),+))? $({$($field: $ty),*})?,)*\n"
        "        }\n"
        "        impl Wire for $name {\n"
        "            fn write(self, out: &mut WordWriter<'_>) {\n"
        "                match self {\n"
        "                    $(Self::$variant $(($($arg),+))? $({$($field),*})? => {\n"
        "                        out.put($tag);\n"
        "                        $($($arg.write(out);)+)?\n"
        "                        $($($field.write(out);)*)?\n"
        "                    },)*\n"
        "                }\n"
        "            }\n"
        "        }\n"
        "    };\n"
        "}\n"
        "wire_enum! {\n"
        "    /// AIR local kinds\n"
        "    pub enum LocalKind {\n"
        "        Return = 0,\n"
        "        Param(index: u32, ty: AirTy) = 1,\n"
        "        Span { start: u32, end: u32 } = 2,\n"
        "    }\n"
        "}\n";

    mb_me_init(&me);
    mb_tok_stream_init(&out);
    CHECK(mb_me_expand_source(&me, src, strlen(src), &out));
    check_format_relex_roundtrip(&out);

    CHECK_TOKS(&out, "enum Op { Nop, Const, Param, }");
    CHECK_TOKS(&out, "if byte == Self::Param as u8 { return Some(Self::Param); }");
    CHECK_TOKS(&out, "pub enum Tag { Nop, Const, LoadPlace = 0x80, StorePlace, }");
    CHECK_TOKS(&out, "pub enum LocalKind { Return, Param(u32, AirTy), Span { start: u32, end: u32 }, }");
    CHECK_TOKS(&out, "Self::Return => { out.put(0); }");
    CHECK_TOKS(&out, "Self::Param(index, ty) => { out.put(1); index.write(out); ty.write(out); }");
    CHECK_TOKS(&out, "Self::Span { start, end } => { out.put(2); start.write(out); end.write(out); }");

    mb_tok_stream_free(&out);
    mb_me_free(&me);
}

/* =========================================================================
 * 5. Recursion Fuel & Hygiene Scope Tagging
 * ========================================================================= */

static void test_recursion_limit_and_token_limit(void) {
    MbMacroExpander me;
    MbTokStream out;

    const char *inf_direct =
        "macro_rules! spin { ($x:expr) => { spin!($x) }; }\n"
        "spin!(1);\n";

    const char *inf_mutual =
        "macro_rules! ping { ($x:expr) => { pong!($x) }; }\n"
        "macro_rules! pong { ($x:expr) => { ping!($x) }; }\n"
        "ping!(42);\n";

    const char *bomb =
        "macro_rules! dup { ($($t:tt)*) => { $($t)* $($t)* }; }\n"
        "dup!(dup!(dup!(dup!(dup!(dup!(dup!(dup!(dup!(dup!(a b c d))))))))));\n";

    mb_me_init(&me);
    mb_me_set_max_depth(&me, 16u);
    mb_tok_stream_init(&out);
    CHECK(!mb_me_expand_source(&me, inf_direct, strlen(inf_direct), &out));
    CHECK(mb_me_last_error(&me)->kind == MB_ME_ERR_RECURSION_LIMIT);
    mb_tok_stream_free(&out);

    CHECK(!mb_me_expand_source(&me, inf_mutual, strlen(inf_mutual), &out));
    CHECK(mb_me_last_error(&me)->kind == MB_ME_ERR_RECURSION_LIMIT);
    mb_tok_stream_free(&out);

    mb_me_set_max_depth(&me, 128u);
    mb_me_set_max_output_tokens(&me, 500u);
    CHECK(!mb_me_expand_source(&me, bomb, strlen(bomb), &out));
    CHECK(mb_me_last_error(&me)->kind == MB_ME_ERR_TOKEN_LIMIT);
    mb_tok_stream_free(&out);

    mb_me_free(&me);
}

static void test_hygiene_scope_tagging(void) {
    MbMacroExpander me;
    MbTokStream out;
    const char *src =
        "macro_rules! bind_tmp {\n"
        "    ($user_var:ident) => { { let tmp = $user_var; tmp } };\n"
        "}\n"
        "macro_rules! outer_wrap {\n"
        "    ($v:ident) => { { let mid = $v; bind_tmp!(mid) } };\n"
        "}\n"
        "bind_tmp!(caller_a);\n"
        "bind_tmp!(caller_b);\n"
        "outer_wrap!(caller_c);\n";
    uint32_t tmp_scopes[3] = { 0u, 0u, 0u };
    size_t tmp_seen = 0u;
    uint32_t mid_decl_scope = 0u;
    uint32_t mid_used_scope = 0u;
    size_t mid_seen = 0u;
    size_t i;

    mb_me_init(&me);
    mb_tok_stream_init(&out);
    CHECK(mb_me_expand_source(&me, src, strlen(src), &out));

    for (i = 0u; i < out.len; i += 1u) {
        const MbTok *t = &out.items[i];
        if (t->kind == MB_TOK_IDENT &&
            (strcmp(t->text, "caller_a") == 0 ||
             strcmp(t->text, "caller_b") == 0 ||
             strcmp(t->text, "caller_c") == 0)) {
            CHECK(t->hygiene_scope == 0u);
        }
        if (t->kind == MB_TOK_IDENT && strcmp(t->text, "tmp") == 0) {
            CHECK(t->hygiene_scope > 0u);
            if (i > 0u && out.items[i - 1u].kind == MB_TOK_KW_LET) {
                CHECK(tmp_seen < 3u);
                tmp_scopes[tmp_seen] = t->hygiene_scope;
                tmp_seen += 1u;
            }
        }
        if (t->kind == MB_TOK_IDENT && strcmp(t->text, "mid") == 0) {
            CHECK(t->hygiene_scope > 0u);
            if (mid_seen == 0u) {
                mid_decl_scope = t->hygiene_scope;
            } else {
                mid_used_scope = t->hygiene_scope;
            }
            mid_seen += 1u;
        }
    }

    CHECK(tmp_seen == 3u);
    CHECK(tmp_scopes[0] != tmp_scopes[1]);
    CHECK(tmp_scopes[1] != tmp_scopes[2]);
    CHECK(tmp_scopes[0] != tmp_scopes[2]);

    CHECK(mid_seen == 2u);
    CHECK(mid_decl_scope == mid_used_scope);
    CHECK(mid_decl_scope != 0u);
    CHECK(mid_decl_scope != tmp_scopes[2]);

    mb_tok_stream_free(&out);
    mb_me_free(&me);
}

/* =========================================================================
 * 6. All Built-in Macros
 * ========================================================================= */

static bool custom_cfg_cb(void *ud, const char *key, size_t klen, const char *val, size_t vlen) {
    uint32_t *calls = (uint32_t *)ud;
    *calls += 1u;
    if (val == NULL) {
        return (klen == 4u && memcmp(key, "unix", 4u) == 0) ||
               (klen == 16u && memcmp(key, "debug_assertions", 16u) == 0);
    }
    return (klen == 9u && memcmp(key, "target_os", 9u) == 0 &&
            vlen == 5u && memcmp(val, "macos", 5u) == 0);
}

static bool custom_env_cb(void *ud, const char *name, size_t nlen, const char **out_v, size_t *out_l) {
    (void)ud;
    if (nlen == 7u && memcmp(name, "APP_VER", 7u) == 0) {
        *out_v = "2.5.0";
        *out_l = 5u;
        return true;
    }
    return false;
}

static bool custom_inc_cb(
    void *ud,
    const char *base_file,
    const char *rel_path,
    size_t rel_len,
    const char **out_d,
    size_t *out_l
) {
    (void)ud;
    (void)base_file;
    if (rel_len == 9u && memcmp(rel_path, "cb_inc.rs", 9u) == 0) {
        *out_d = "from_cb";
        *out_l = 7u;
        return true;
    }
    return false;
}

static void test_builtin_cfg_env_include_location(void) {
    MbMacroExpander me;
    MbTokStream out;
    uint32_t cfg_calls = 0u;
    static const char bin_data[5] = { 'A', '\0', '\x7f', (char)0xFF, 'Z' };
    const char *src =
        "let c1 = cfg!(all(unix, target_os = \"macos\", not(windows)));\n"
        "let c2 = cfg!(any(windows, target_os = \"linux\"));\n"
        "let c3 = cfg!(all());\n"
        "let c4 = cfg!(any());\n"
        "let e1 = env!(\"APP_VER\");\n"
        "let e2 = option_env!(\"APP_VER\");\n"
        "let e3 = option_env!(\"UNSET_VAR\");\n"
        "let s1 = include_str!(\"hello.txt\");\n"
        "let s2 = include_str!(concat!(\"cb_\", \"inc.rs\"));\n"
        "let b1 = include_bytes!(\"blob.bin\");\n"
        "let f = file!();\n"
        "let m = module_path!();\n"
        "let ln = line!();\n"
        "let cl = column!();\n";

    mb_me_init(&me);
    mb_me_set_file_name(&me, "crates/blaze-typeck/src/typed_body/mod.rs");
    mb_me_set_module_path(&me, "blaze_typeck::typed_body");
    mb_me_set_cfg_callback(&me, custom_cfg_cb, &cfg_calls);
    mb_me_set_env_callback(&me, custom_env_cb, NULL);
    mb_me_set_include_callback(&me, custom_inc_cb, NULL);
    CHECK(mb_me_add_virtual_file(&me, "hello.txt", "hi\nthere", 8u));
    CHECK(mb_me_add_virtual_file(&me, "blob.bin", bin_data, sizeof(bin_data)));

    mb_tok_stream_init(&out);
    CHECK(mb_me_expand_source(&me, src, strlen(src), &out));
    check_format_relex_roundtrip(&out);
    CHECK(cfg_calls >= 4u);

    CHECK_TOKS(&out, "let c1 = true;");
    CHECK_TOKS(&out, "let c2 = false;");
    CHECK_TOKS(&out, "let c3 = true;");
    CHECK_TOKS(&out, "let c4 = false;");
    CHECK_TOKS(&out, "let e1 = \"2.5.0\";");
    CHECK_TOKS(&out, "let e2 = ::core::option::Option::Some(\"2.5.0\");");
    CHECK_TOKS(&out, "let e3 = ::core::option::Option::None::<&'static str>;");
    CHECK_TOKS(&out, "let s1 = \"hi\\nthere\";");
    CHECK_TOKS(&out, "let s2 = \"from_cb\";");
    CHECK_TOKS(&out, "let b1 = b\"A\\0\\x7f\\xffZ\";");
    CHECK_TOKS(&out, "let f = \"crates/blaze-typeck/src/typed_body/mod.rs\";");
    CHECK_TOKS(&out, "let m = \"blaze_typeck::typed_body\";");
    CHECK_TOKS(&out, "let ln = 13u32;");
    CHECK_TOKS(&out, "let cl = 10u32;");
    mb_tok_stream_free(&out);

    /* Missing env! with custom message */
    CHECK(!mb_me_expand_source(&me, "env!(\"NOPE\", \"custom missing msg\")", 34u, &out));
    CHECK(mb_me_last_error(&me)->kind == MB_ME_ERR_ENV_MISSING);
    CHECK(contains_substr(mb_me_last_error(&me)->message, "custom missing msg"));
    mb_tok_stream_free(&out);

    /* Missing include_str! */
    CHECK(!mb_me_expand_source(&me, "include_str!(\"missing.txt\")", 27u, &out));
    CHECK(mb_me_last_error(&me)->kind == MB_ME_ERR_INCLUDE_MISSING);
    mb_tok_stream_free(&out);

    mb_me_free(&me);
}

static void test_builtin_concat_stringify_matches_vec(void) {
    MbMacroExpander me;
    MbTokStream out;
    const char *src =
        "let k = concat!(\"v\", 1u32, '.', 0x10, \"-\", true, \"-\", -5, \"-\", stringify!(a + b));\n"
        "let s = stringify!(foo!(1 + 2));\n"
        "let m1 = matches!(kind, Self::MutRef | Self::MutSlice | Self::RawMut);\n"
        "let m2 = ::core::matches!(opt, Some(v) if v > 10);\n"
        "let v0 = vec![];\n"
        "let v1 = vec![0u8; 64];\n"
        "let v2 = ::alloc::vec![1, 2, 3,];\n";

    mb_me_init(&me);
    mb_tok_stream_init(&out);
    CHECK(mb_me_expand_source(&me, src, strlen(src), &out));
    check_format_relex_roundtrip(&out);

    CHECK_TOKS(&out, "let k = \"v1.16-true--5-a + b\";");
    /* stringify! must NOT expand inner foo! */
    CHECK_TOKS(&out, "let s = \"foo!(1 + 2)\";");
    CHECK_TOKS(&out, "let m1 = match (kind) { Self::MutRef | Self::MutSlice | Self::RawMut => true, _ => false };");
    CHECK_TOKS(&out, "let m2 = match (opt) { Some(v) if v > 10 => true, _ => false };");
    CHECK_TOKS(&out, "let v0 = ::alloc::vec::Vec::new();");
    CHECK_TOKS(&out, "let v1 = ::alloc::vec::from_elem(0u8, 64);");
    CHECK_TOKS(&out, "let v2 = ::alloc::vec::Vec::from([1, 2, 3,]);");

    mb_tok_stream_free(&out);
    mb_me_free(&me);
}

static void test_builtin_asserts_panics_and_format_write(void) {
    MbMacroExpander me;
    MbTokStream out;
    const char *src =
        "assert!(x > 0);\n"
        "assert!(x > 0, \"bad x = {x:?}\");\n"
        "assert_eq!(a, b);\n"
        "assert_ne!(a, b, \"equal: {}\", a);\n"
        "debug_assert!(ready);\n"
        "panic!();\n"
        "unreachable!();\n"
        "unimplemented!(\"soon\");\n"
        "todo!();\n"
        "let fa = format_args!(\"{{ok}} {0} {x:x} {y:?}\", 10, y = 20);\n"
        "let w1 = write!(buf, \"hello {}\", name);\n"
        "let w2 = writeln!(buf, \"val={val}\");\n"
        "let w3 = writeln!(buf);\n";

    /* First with debug_assertions OFF */
    mb_me_init(&me);
    mb_tok_stream_init(&out);
    CHECK(mb_me_expand_source(&me, src, strlen(src), &out));
    check_format_relex_roundtrip(&out);

    CHECK_TOKS(&out, "if !(x > 0) { ::core::panicking::panic(\"assertion failed: x > 0\"); }");
    CHECK_TOKS(&out, "::core::fmt::ArgumentV1::new_debug(&(x))");
    CHECK_TOKS(&out, "match (&(a), &(b)) { (left_val, right_val) => { "
                     "if !(*left_val == *right_val) { "
                     "::core::panicking::panic(\"assertion `left == right` failed\"); } } }");
    CHECK_TOKS(&out, "if (*left_val == *right_val)");
    /* Verify assert_eq! hygiene: left_val/right_val > 0 while user a/b == 0 */
    {
        size_t ti;
        bool saw_lv = false;
        bool saw_rv = false;
        for (ti = 0u; ti < out.len; ti += 1u) {
            if (out.items[ti].kind == MB_TOK_IDENT && strcmp(out.items[ti].text, "left_val") == 0) {
                CHECK(out.items[ti].hygiene_scope > 0u);
                saw_lv = true;
            }
            if (out.items[ti].kind == MB_TOK_IDENT && strcmp(out.items[ti].text, "right_val") == 0) {
                CHECK(out.items[ti].hygiene_scope > 0u);
                saw_rv = true;
            }
            if (out.items[ti].kind == MB_TOK_IDENT &&
                (strcmp(out.items[ti].text, "a") == 0 || strcmp(out.items[ti].text, "b") == 0)) {
                CHECK(out.items[ti].hygiene_scope == 0u);
            }
        }
        CHECK(saw_lv && saw_rv);
    }
    /* debug_assert! disabled -> empty block {} */
    CHECK_TOKS(&out, "{};");
    CHECK_TOKS(&out, "::core::panicking::panic(\"explicit panic\");");
    CHECK_TOKS(&out, "::core::panicking::panic(\"internal error: entered unreachable code\");");
    CHECK_TOKS(&out, "::core::panicking::panic(\"not yet implemented\");");
    CHECK_TOKS(&out, "::core::fmt::Arguments::new_v1("
                     "&[\"{ok} \", \" \", \" \", \"\"], "
                     "&[::core::fmt::ArgumentV1::new_display(&(10)), "
                     "::core::fmt::ArgumentV1::new_lower_hex(&(x)), "
                     "::core::fmt::ArgumentV1::new_debug(&(20))])");
    CHECK_TOKS(&out, "::core::fmt::Write::write_fmt(&mut (buf), "
                     "::core::fmt::Arguments::new_v1(&[\"hello \", \"\"], "
                     "&[::core::fmt::ArgumentV1::new_display(&(name))]))");
    CHECK_TOKS(&out, "::core::fmt::Write::write_fmt(&mut (buf), "
                     "::core::fmt::Arguments::new_v1(&[\"val=\", \"\\n\"], "
                     "&[::core::fmt::ArgumentV1::new_display(&(val))]))");
    CHECK_TOKS(&out, "::core::fmt::Write::write_str(&mut (buf), \"\\n\")");
    mb_tok_stream_free(&out);

    /* Now with debug_assertions ON */
    CHECK(mb_me_add_cfg_flag(&me, "debug_assertions"));
    CHECK(mb_me_expand_source(&me, "debug_assert!(ready);", 21u, &out));
    CHECK_TOKS(&out, "if !(ready) { ::core::panicking::panic(\"assertion failed: ready\"); }");
    mb_tok_stream_free(&out);

    mb_me_free(&me);
}

/* =========================================================================
 * 7. Edge Cases: Non-macro '!', invalid defs, unbound metavars
 * ========================================================================= */

static void test_non_macro_bang_and_error_diagnostics(void) {
    MbMacroExpander me;
    MbTokStream out;

    const char *non_macros =
        "fn diverge(a: bool, b: u32) -> ! {\n"
        "    if !a && b != 0 { loop {} }\n"
        "    loop {}\n"
        "}\n"
        "impl Trait for ! { fn f() -> ! { loop {} } }\n";

    mb_me_init(&me);
    mb_me_set_error_on_unknown_macro(&me, true);
    mb_tok_stream_init(&out);
    CHECK(mb_me_expand_source(&me, non_macros, strlen(non_macros), &out));
    CHECK_TOKS(&out, "fn diverge(a: bool, b: u32) -> !");
    CHECK_TOKS(&out, "if !a && b != 0");
    CHECK_TOKS(&out, "impl Trait for !");
    mb_tok_stream_free(&out);

    /* Invalid fragment specifier */
    CHECK(!mb_me_expand_source(&me, "macro_rules! bad { ($x:bogus) => { $x }; }", 42u, &out));
    CHECK(mb_me_last_error(&me)->kind == MB_ME_ERR_INVALID_DEF);
    mb_tok_stream_free(&out);

    /* Unbound metavar in template */
    CHECK(!mb_me_expand_source(&me, "macro_rules! u { ($x:ident) => { $y }; } u!(a);", 47u, &out));
    CHECK(mb_me_last_error(&me)->kind == MB_ME_ERR_UNBOUND_METAVAR);
    mb_tok_stream_free(&out);

    /* Strict unknown macro */
    CHECK(!mb_me_expand_source(&me, "totally_unknown!(1, 2);", 23u, &out));
    CHECK(mb_me_last_error(&me)->kind == MB_ME_ERR_UNKNOWN_MACRO);
    mb_tok_stream_free(&out);

    /* Non-strict unknown macro preserves call and expands inner macros */
    mb_me_set_error_on_unknown_macro(&me, false);
    CHECK(mb_me_expand_source(&me, "ext_mac!(stringify!(hi));", 25u, &out));
    CHECK_TOKS(&out, "ext_mac!(\"hi\");");
    mb_tok_stream_free(&out);

    mb_me_free(&me);
}

static void test_nested_macros_in_builtin_secondary_args(void) {
    MbMacroExpander me;
    MbTokStream out;
    const char *src =
        "assert_eq!(a, vec![1, 2], \"bad: {}\", stringify!(x + y));\n"
        "let m = matches!(opt, Some(v) if cfg!(unix));\n"
        "let v = vec![0u8; if cfg!(unix) { 8 } else { 4 }];\n"
        "let w = writeln!(buf, concat!(\"k=\", \"{}\"), stringify!(foo));\n";

    mb_me_init(&me);
    CHECK(mb_me_add_cfg_flag(&me, "unix"));
    mb_tok_stream_init(&out);
    CHECK(mb_me_expand_source(&me, src, strlen(src), &out));
    check_format_relex_roundtrip(&out);

    CHECK_TOKS(&out, "::alloc::vec::Vec::from([1, 2])");
    CHECK_TOKS(&out, "::core::fmt::ArgumentV1::new_display(&(\"x + y\"))");
    CHECK_TOKS(&out, "let m = match (opt) { Some(v) if true => true, _ => false };");
    CHECK_TOKS(&out, "let v = ::alloc::vec::from_elem(0u8, if true { 8 } else { 4 });");
    CHECK_TOKS(&out, "let w = ::core::fmt::Write::write_fmt(&mut (buf), "
                     "::core::fmt::Arguments::new_v1(&[\"k=\", \"\\n\"], "
                     "&[::core::fmt::ArgumentV1::new_display(&(\"foo\"))]));");

    mb_tok_stream_free(&out);
    mb_me_free(&me);
}

int main(void) {
    (void)printf("=== mblaze declarative macro expander test suite ===\n");
    RUN_TEST(test_token_tree_and_stream_roundtrip);
    RUN_TEST(test_token_list_bridge_and_unbalanced_errors);
    RUN_TEST(test_all_14_fragment_specifiers);
    RUN_TEST(test_ident_rejects_underscore_and_number);
    RUN_TEST(test_repetitions_separators_and_backtracking);
    RUN_TEST(test_lockstep_mismatch_and_macro_generating_macro);
    RUN_TEST(test_blaze_packed_flags_and_crate_resolution);
    RUN_TEST(test_blaze_ids_enum_dispatch_and_vec_in);
    RUN_TEST(test_blaze_wire_enum_and_opcodes_3level_nested_reps);
    RUN_TEST(test_recursion_limit_and_token_limit);
    RUN_TEST(test_hygiene_scope_tagging);
    RUN_TEST(test_builtin_cfg_env_include_location);
    RUN_TEST(test_builtin_concat_stringify_matches_vec);
    RUN_TEST(test_builtin_asserts_panics_and_format_write);
    RUN_TEST(test_non_macro_bang_and_error_diagnostics);
    RUN_TEST(test_nested_macros_in_builtin_secondary_args);
    (void)printf("=== PASS: %u tests, %u assertions ===\n", g_tests_run, g_assertions);
    return 0;
}
