#include "const_eval.h"
#include "macro_expand.h"
#include "parser.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static unsigned checks;
static unsigned tests;

#define CHECK(condition) do { \
    if (!(condition)) { \
        (void)fprintf(stderr, "%s:%d: %s\n", __FILE__, __LINE__, #condition); \
        exit(EXIT_FAILURE); \
    } \
    ++checks; \
} while (0)

#define RUN(test) do { \
    test(); \
    ++tests; \
    (void)printf("PASS %s\n", #test); \
} while (0)

static const char pins_source[] = "crates/blaze-pins/src/lib.rs";
static const char rust_answers[] = "pins/answers/rustc.json";

static char *read_file(const char *path, size_t *len)
{
    FILE *file = fopen(path, "rb");
    long end;
    char *data;

    if (file == NULL) {
        perror(path);
        exit(EXIT_FAILURE);
    }
    CHECK(fseek(file, 0, SEEK_END) == 0);
    end = ftell(file);
    CHECK(end >= 0 && (uintmax_t)end < SIZE_MAX);
    *len = (size_t)end;
    CHECK(fseek(file, 0, SEEK_SET) == 0);
    data = malloc(*len + 1u);
    CHECK(data != NULL);
    CHECK(fread(data, 1, *len, file) == *len);
    CHECK(fclose(file) == 0);
    data[*len] = '\0';
    return data;
}

static void expand(MbMacroExpander *me, const char *src, size_t len, MbTokStream *out)
{
    bool ok = mb_me_expand_source(me, src, len, out);
    if (!ok) {
        (void)fprintf(stderr, "macro expansion: %s\n", mb_me_last_error(me)->message);
    }
    CHECK(ok);
}

static bool token_text(const MbTok *tok, const char *text)
{
    return tok->text_len == strlen(text) && memcmp(tok->text, text, tok->text_len) == 0;
}

static bool has_tokens(const MbTokStream *stream, const char *text)
{
    MbTokStream expected;
    MbMeError error;
    size_t count;
    bool found = false;

    mb_tok_stream_init(&expected);
    CHECK(mb_tok_stream_lex(text, strlen(text), &expected, &error));
    count = expected.len;
    if (count != 0 && expected.items[count - 1u].kind == MB_TOK_EOF) {
        --count;
    }
    for (size_t i = 0; count <= stream->len - i; ++i) {
        size_t j = 0;
        while (j < count && stream->items[i + j].kind == expected.items[j].kind &&
               stream->items[i + j].text_len == expected.items[j].text_len &&
               memcmp(stream->items[i + j].text, expected.items[j].text,
                      expected.items[j].text_len) == 0) {
            ++j;
        }
        if (j == count) {
            found = true;
            break;
        }
    }
    mb_tok_stream_free(&expected);
    if (!found) {
        char *actual = NULL;
        (void)fprintf(stderr, "missing token sequence: %s\n", text);
        if (mb_tok_stream_format(stream, &actual, NULL)) {
            (void)fprintf(stderr, "%.2000s\n", actual);
        }
        free(actual);
    }
    return found;
}

static void check_payload(const MbTokStream *stream, const char *name, MbTokKind kind,
                          const char *data, size_t len)
{
    const MbTok *literal = NULL;

    for (size_t i = 0; i + 2u < stream->len; ++i) {
        if (stream->items[i].kind == MB_TOK_KW_CONST && token_text(&stream->items[i + 1u], name)) {
            size_t j = i + 2u;
            while (j < stream->len && stream->items[j].kind != MB_TOK_EQ &&
                   stream->items[j].kind != MB_TOK_SEMI) {
                ++j;
            }
            if (j + 2u < stream->len && stream->items[j].kind == MB_TOK_EQ &&
                stream->items[j + 2u].kind == MB_TOK_SEMI) {
                literal = &stream->items[j + 1u];
            }
            break;
        }
    }
    if (literal == NULL) {
        (void)fprintf(stderr, "missing expanded literal initializer for %s\n", name);
    }
    CHECK(literal != NULL && literal->kind == kind);
    CHECK(literal->str_val_len == len && memcmp(literal->str_val, data, len) == 0);
}

static void test_macro_expand_real_blaze_pins(void)
{
    static const struct { const char *name; const char *path; } pins[] = {
        { "TOOLCHAIN_TEXT", "pins/toolchain" },
        { "RUST_TXT", "pins/rust.txt" },
        { "LLVM_JSON", "pins/llvm.json" },
        { "CLANG_JSON", "pins/clang.json" },
        { "CLANG_ANSWERS_JSON", "pins/answers/clang.json" },
        { "BASE_TOOLS_JSON", "pins/base-tools.json" },
        { "ANSWERS_JSON", rust_answers }
    };
    MbMacroExpander me;
    MbTokStream tokens;
    size_t len;
    char *source = read_file(pins_source, &len);

    mb_me_init(&me);
    mb_tok_stream_init(&tokens);
    mb_me_set_file_name(&me, pins_source);
    expand(&me, source, len, &tokens);
    for (size_t i = 0; i < sizeof pins / sizeof pins[0]; ++i) {
        size_t pin_len;
        char *data = read_file(pins[i].path, &pin_len);
        check_payload(&tokens, pins[i].name, MB_TOK_STRING, data, pin_len);
        free(data);
    }
    CHECK(has_tokens(&tokens, "match (at(bytes, k)) { b'0'..=b'9' | b'a'..=b'f' => true, _ => false }"));
    mb_tok_stream_free(&tokens);
    mb_me_free(&me);
    free(source);
}

static const char virtual_main[] = "virtual/src/main.rs";
static const char virtual_extra[] = "virtual/src/fixtures/extra.rs";
static const char included_const[] = "const INCLUDED: usize = 41;";
static const char included_bytes[] = { 'x', '\0', 'y' };

static bool lookup_fixture(void *context, const char *base, const char *path,
                           size_t len, const char **data, size_t *data_len)
{
    static const char extra[] = "include!(\"nested.rs\");";
    static const struct {
        const char *base;
        const char *path;
        const char *data;
        size_t len;
    } files[] = {
        { virtual_main, "fixtures/extra.rs", extra, sizeof extra - 1u },
        { virtual_extra, "nested.rs", included_const, sizeof included_const - 1u },
        { virtual_main, "fixtures/bytes.bin", included_bytes, sizeof included_bytes }
    };

    (void)context;
    for (size_t i = 0; i < sizeof files / sizeof files[0]; ++i) {
        if (strcmp(base, files[i].base) == 0 && len == strlen(files[i].path) &&
            memcmp(path, files[i].path, len) == 0) {
            *data = files[i].data;
            *data_len = files[i].len;
            return true;
        }
    }
    return false;
}

static void test_macro_expand_new_builtins(void)
{
    /* The record! fixture follows format-core's repeated size and offset checks. */
    static const char source[] =
        "const WORDS: usize = offset_of!(TokensRoot, words);"
        "const LEAF: usize = ::core::mem::offset_of!(Outer<u8, Pair<u16, u32>>, inner.leaf,);"
        "const CONCAT: &[u8] = concat_bytes!(b\"ab\", b'c', 0x64u8, [0x65u8, 0x66u8]);"
        "include!(\"fixtures/extra.rs\");"
        "const BYTES: &[u8] = include_bytes!(\"fixtures/bytes.bin\");"
        "const ASSERT: () = ::core::assert!(cond, ::core::concat!(::core::stringify!(Node), \" has padding\"),);"
        "macro_rules! record {"
        "  ($vis:vis struct $name:ident: $version:literal { $($field:ident: $ty:ty),* $(,)? }) => {"
        "    #[repr(C)] $vis struct $name { $($field: $ty,)* }"
        "    const _: () = ::core::assert!(::core::mem::size_of::<$name>()"
        "      == 0 $(+ ::core::mem::size_of::<$ty>())*,"
        "      ::core::concat!(::core::stringify!($name), \" has padding\"),);"
        "    impl $name { const SCHEMA: (u64, &[usize]) = ($version,"
        "      &[$(::core::mem::offset_of!($name, $field),)*]); }"
        "  };"
        "}"
        "record!(pub struct Node: 7 { first: u32, second: u32, });";
    static const char error[] = "compile_error!(concat!(\"bad \", \"pin\"));";
    MbMacroExpander me;
    MbTokStream tokens;

    mb_me_init(&me);
    mb_tok_stream_init(&tokens);
    mb_me_set_file_name(&me, virtual_main);
    mb_me_set_include_callback(&me, lookup_fixture, NULL);
    expand(&me, source, sizeof source - 1u, &tokens);
    CHECK(has_tokens(&tokens, "const WORDS: usize = __mb_offset_of::<TokensRoot>(\"words\");"));
    CHECK(has_tokens(&tokens, "const LEAF: usize = __mb_offset_of::<Outer<u8, Pair<u16, u32>> >(\"inner.leaf\");"));
    check_payload(&tokens, "CONCAT", MB_TOK_BYTE_STRING, "abcdef", 6u);
    CHECK(has_tokens(&tokens, included_const));
    check_payload(&tokens, "BYTES", MB_TOK_BYTE_STRING, included_bytes, sizeof included_bytes);
    CHECK(has_tokens(&tokens, "const ASSERT: () = if !(cond) { ::core::panicking::panic_fmt("
                     "::core::fmt::Arguments::new_const(&[\"Node has padding\"])); };"));
    CHECK(has_tokens(&tokens, "#[repr(C)] pub struct Node { first: u32, second: u32, }"));
    CHECK(has_tokens(&tokens, "const SCHEMA: (u64, &[usize]) = (7, &[__mb_offset_of::<Node>(\"first\"), __mb_offset_of::<Node>(\"second\"),]);"));
    mb_tok_stream_free(&tokens);
    mb_tok_stream_init(&tokens);

    CHECK(!mb_me_expand_source(&me, error, sizeof error - 1u, &tokens));
    CHECK(mb_me_last_error(&me)->kind == MB_ME_ERR_COMPILE_ERROR);
    CHECK(strstr(mb_me_last_error(&me)->message, "bad pin") != NULL);
    mb_tok_stream_free(&tokens);
    mb_me_free(&me);
}

static MbModule parse(MbArena *arena, const char *filename, const char *source, size_t len)
{
    MbTokenList input, expanded;
    MbMacroEnv macros;
    MbModule module;

    mb_macro_env_init(&macros);
    CHECK(mb_lex_all(arena, filename, source, len, &input, stderr));
    CHECK(mb_expand_macros(arena, filename, &input, &expanded, &macros, stderr));
    CHECK(mb_parse_module(arena, filename, &expanded, &macros, &module, stderr));
    mb_macro_env_free(&macros);
    return module;
}

static char *register_file(MbConstEnv *env, const char *filename)
{
    size_t len;
    char *source = read_file(filename, &len);
    MbModule module = parse(env->arena, filename, source, len);
    CHECK(mb_const_env_register_module(env, &module));
    return source;
}

static void register_source(MbConstEnv *env, const char *source)
{
    MbModule module = parse(env->arena, "<cluster7>", source, strlen(source));
    CHECK(mb_const_env_register_module(env, &module));
}

/* Parse a fresh expression without registering its wrapper as a const item. */
static MbConstVal eval_expr(MbConstEnv *env, const char *expression)
{
    static const char prefix[] = "const PROBE: () = ";
    size_t size = sizeof prefix + strlen(expression) + 1u;
    char *source = mb_arena_alloc(env->arena, size, 1u);
    MbModule module;
    MbConstVal value;
    bool ok;

    (void)snprintf(source, size, "%s%s;", prefix, expression);
    module = parse(env->arena, "<expression>", source, size - 1u);
    CHECK(module.item_count == 1u && module.items[0]->kind == MB_ITEM_CONST);
    ok = mb_const_eval_expr(env, module.items[0]->const_val, &value);
    if (!ok) {
        (void)fprintf(stderr, "evaluating %.100s: %s\n", expression, env->last_err.message);
    }
    CHECK(ok);
    return value;
}

static MbConstVal eval_const(MbConstEnv *env, const char *name)
{
    MbConstVal value;
    bool ok = mb_const_eval_const(env, mb_str_from_cstr(name), &value);
    if (!ok) {
        (void)fprintf(stderr, "evaluating %s: %s\n", name, env->last_err.message);
    }
    CHECK(ok);
    return value;
}

static uint64_t uint_value(MbConstVal value)
{
    uint64_t number;
    CHECK(mb_cval_as_u64(&value, &number));
    return number;
}

static MbStr string_value(MbConstVal value)
{
    CHECK(value.kind == MB_CVAL_STR && value.v.str.len != 0);
    return value.v.str;
}

static void check_text(MbConstVal value, const char *text)
{
    CHECK(mb_str_eq_cstr(string_value(value), text));
}

static void check_bytes(MbConstVal value, const char *bytes, size_t len)
{
    CHECK(value.kind == MB_CVAL_ARRAY && value.v.arr.len == len);
    for (size_t i = 0; i < len; ++i) {
        CHECK(uint_value(value.v.arr.elems[i]) == (unsigned char)bytes[i]);
    }
}

static MbConstVal field(MbConstVal value, const char *name)
{
    CHECK(value.kind == MB_CVAL_STRUCT);
    for (size_t i = 0; i < value.v.st.field_count; ++i) {
        if (mb_str_eq_cstr(value.v.st.fields[i].name, name)) {
            return *value.v.st.fields[i].val;
        }
    }
    (void)fprintf(stderr, "missing field: %s\n", name);
    exit(EXIT_FAILURE);
}

static void check_bool(MbConstVal value, bool expected)
{
    CHECK(value.kind == MB_CVAL_BOOL && value.v.b == expected);
}

static void check_fn_bool(MbConstEnv *env, const char *name, const char *first,
                          const char *second, bool expected)
{
    MbConstVal args[2], result;
    size_t count = 1u;

    args[0] = mb_cval_str(mb_str_from_cstr(first));
    if (second != NULL) {
        args[1] = mb_cval_str(mb_str_from_cstr(second));
        count = 2u;
    }
    CHECK(mb_const_eval_fn_call(env, mb_str_from_cstr(name), args, count, &result));
    check_bool(result, expected);
}

static void test_const_eval_real_blaze_pins(void)
{
    static const struct { const char *name; const char *member; } rust_fields[] = {
        { "TOOLCHAIN", "toolchain" }, { "DATE", "date" }, { "CHANNEL", "channel" },
        { "RUSTC_V", "rustc_v" }, { "RUSTC_VERSION", "rustc_version" }, { "RELEASE", "release" },
        { "COMMIT_HASH", "commit" }, { "COMMIT_DATE", "commit_date" },
        { "CARGO_V", "cargo_v" }, { "CARGO_VERSION", "cargo_version" }
    };
    static const char llvm_label[] = "LLVM version: ";
    MbArena arena;
    MbConstEnv env;
    char *source, *answers;
    const char *llvm, *end;
    size_t answers_len;
    uint64_t count;
    MbConstVal archives, rust, triple, small, bytes;
    MbStr llvm_version, answered;

    mb_arena_init(&arena, 4096u);
    mb_const_env_init(&env, &arena, stderr);
    source = register_file(&env, pins_source);
    count = uint_value(eval_const(&env, "ARCHIVE_COUNT"));
    CHECK(count > 0 && count == 16u);
    archives = eval_const(&env, "ARCHIVES");
    CHECK(archives.kind == MB_CVAL_ARRAY && archives.v.arr.len == count);
    for (size_t i = 0; i < archives.v.arr.len; ++i) {
        MbConstVal archive = archives.v.arr.elems[i];
        MbConstVal file = field(archive, "file");
        CHECK(mb_str_eq_cstr(archive.v.st.type_name, "Archive"));
        (void)string_value(field(archive, "host"));
        (void)string_value(field(archive, "package"));
        (void)string_value(field(archive, "target"));
        CHECK(string_value(field(file, "sha256")).len == 64u);
        CHECK(uint_value(field(file, "bytes")) > 0);
    }

    rust = eval_const(&env, "RUST");
    CHECK(rust.kind == MB_CVAL_STRUCT && mb_str_eq_cstr(rust.v.st.type_name, "Rust"));
    for (size_t i = 0; i < sizeof rust_fields / sizeof rust_fields[0]; ++i) {
        MbStr expected = string_value(field(rust, rust_fields[i].member));
        CHECK(mb_str_eq(string_value(eval_const(&env, rust_fields[i].name)), expected));
    }
    CHECK(string_value(eval_const(&env, "COMMIT_HASH")).len == 40u);
    triple = eval_const(&env, "RUSTC_RELEASE_TRIPLE");
    CHECK(triple.kind == MB_CVAL_STRUCT && triple.v.st.is_tuple && triple.v.st.field_count == 3u);
    CHECK(uint_value(field(triple, "0")) >= 1u);
    CHECK(uint_value(field(triple, "1")) >= 76u);
    CHECK(uint_value(field(triple, "2")) <= UINT16_MAX);

    (void)string_value(eval_const(&env, "LLVM_VERSION"));
    CHECK(string_value(eval_const(&env, "LLVM_COMMIT")).len == 40u);
    (void)string_value(eval_const(&env, "CLANG_VERSION"));
    answered = string_value(eval_const(&env, "ANSWERED_VERSION"));
    CHECK(mb_str_eq(answered, string_value(eval_const(&env, "RUSTC_VERSION"))));

    answers = read_file(rust_answers, &answers_len);
    llvm = strstr(answers, llvm_label);
    CHECK(llvm != NULL);
    llvm += sizeof llvm_label - 1u;
    end = strchr(llvm, '\\');
    CHECK(end != NULL && end > llvm);
    llvm_version = string_value(eval_const(&env, "RUSTC_LLVM"));
    CHECK(mb_str_eq(llvm_version, (MbStr){ llvm, (size_t)(end - llvm) }));
    small = eval_const(&env, "RUSTC_LLVM_BYTES");
    CHECK(uint_value(field(small, "len")) == llvm_version.len);
    bytes = field(small, "bytes");
    CHECK(bytes.kind == MB_CVAL_ARRAY && bytes.v.arr.len == 64u);
    CHECK(llvm_version.len <= bytes.v.arr.len);
    for (size_t i = 0; i < llvm_version.len; ++i) {
        CHECK(uint_value(bytes.v.arr.elems[i]) == (unsigned char)llvm[i]);
    }

    check_fn_bool(&env, "cfg_version_holds", "1.76", NULL, true);
    check_fn_bool(&env, "cfg_version_holds", "99.0", NULL, false);
    check_fn_bool(&env, "cfg_version_holds", "..", NULL, false);
    check_fn_bool(&env, "eq", "abc", "abc", true);
    check_fn_bool(&env, "eq", "abc", "abd", false);
    free(answers);
    mb_const_env_free(&env);
    mb_arena_free_all(&arena);
    free(source);
}

static void check_variant(MbConstVal value, const char *type, const char *name, size_t count)
{
    CHECK(value.kind == MB_CVAL_ENUM);
    CHECK(mb_str_eq_cstr(value.v.en.enum_name, type));
    CHECK(mb_str_eq_cstr(value.v.en.variant_name, name));
    CHECK(value.v.en.tuple_count == count);
}

static void check_some(MbConstVal value, const char *type, const char *name)
{
    check_variant(value, "Option", "Some", 1u);
    check_variant(value.v.en.tuple_vals[0], type, name, 0u);
}

static void test_const_eval_real_blaze_git_fetch_oid(void)
{
    static const char *const features[] = { "fetch" };
    MbArena arena;
    MbConstEnv env;
    char *source;

    mb_arena_init(&arena, 4096u);
    mb_const_env_init(&env, &arena, stderr);
    mb_set_active_features(features, sizeof features / sizeof features[0]);
    source = register_file(&env, "crates/blaze-git-fetch/src/oid.rs");
    mb_set_active_features(NULL, 0);
    check_text(eval_expr(&env, "Kind::Commit.name()"), "commit");
    check_text(eval_expr(&env, "Kind::Tree.name()"), "tree");
    check_text(eval_expr(&env, "Kind::Blob.name()"), "blob");
    check_text(eval_expr(&env, "Kind::Tag.name()"), "tag");
    check_some(eval_expr(&env, "Kind::of_pack(1)"), "Kind", "Commit");
    check_some(eval_expr(&env, "Kind::of_pack(4)"), "Kind", "Tag");
    check_variant(eval_expr(&env, "Kind::of_pack(99)"), "Option", "None", 0u);
    mb_const_env_free(&env);
    mb_arena_free_all(&arena);
    free(source);
}

static void test_const_eval_cluster7_surface_and_lir(void)
{
    static const char length[] = "[ItemKind::Function, ItemKind::Struct, ItemKind::Enum].len()";
    static const char source[] =
        "#[repr(u8)] enum ItemKind { Function = 0, Struct = 1, Enum = 2 }"
        "impl ItemKind {"
        "  pub const ALL: [ItemKind; [ItemKind::Function, ItemKind::Struct, ItemKind::Enum].len()]"
        "    = [ItemKind::Function, ItemKind::Struct, ItemKind::Enum];"
        "  pub const fn from_byte(byte: u8) -> Option<ItemKind> {"
        "    match byte { 0 => Some(ItemKind::Function), 1 => Some(ItemKind::Struct),"
        "      2 => Some(ItemKind::Enum), _ => None }"
        "  }"
        "  pub const fn name(self) -> &'static str {"
        "    match self { ItemKind::Function => \"function\", ItemKind::Struct => \"struct\","
        "      ItemKind::Enum => \"enum\" }"
        "  }"
        "}"
        "enum Op { A, B, C }"
        "impl Op {"
        "  pub const ALL: &'static [Op] = &[Op::A, Op::B, Op::C];"
        "  pub const COUNT: usize = Op::ALL.len();"
        "  pub const PLUS: usize = Self::COUNT + 4;"
        "}"
        "enum NotRotated { A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S }"
        "impl NotRotated {"
        "  pub const COUNT: usize = 19;"
        "  pub const ALL: [NotRotated; Self::COUNT] = ["
        "    Self::A, Self::B, Self::C, Self::D, Self::E, Self::F, Self::G, Self::H,"
        "    Self::I, Self::J, Self::K, Self::L, Self::M, Self::N, Self::O, Self::P,"
        "    Self::Q, Self::R, Self::S];"
        "}";
    MbArena arena;
    MbConstEnv env;
    MbConstVal all;

    mb_arena_init(&arena, 4096u);
    mb_const_env_init(&env, &arena, stderr);
    CHECK(uint_value(eval_expr(&env, length)) == 3u);
    register_source(&env, source);
    CHECK(uint_value(eval_expr(&env, length)) == 3u);
    all = eval_expr(&env, "ItemKind::ALL");
    CHECK(all.kind == MB_CVAL_ARRAY && all.v.arr.len == 3u);
    check_variant(all.v.arr.elems[0], "ItemKind", "Function", 0u);
    check_variant(all.v.arr.elems[1], "ItemKind", "Struct", 0u);
    check_variant(all.v.arr.elems[2], "ItemKind", "Enum", 0u);
    check_some(eval_expr(&env, "ItemKind::from_byte(0)"), "ItemKind", "Function");
    check_some(eval_expr(&env, "ItemKind::from_byte(1)"), "ItemKind", "Struct");
    check_some(eval_expr(&env, "ItemKind::from_byte(2)"), "ItemKind", "Enum");
    check_variant(eval_expr(&env, "ItemKind::from_byte(255)"), "Option", "None", 0u);
    check_text(eval_expr(&env, "ItemKind::Function.name()"), "function");
    check_text(eval_expr(&env, "ItemKind::Struct.name()"), "struct");
    check_text(eval_expr(&env, "ItemKind::Enum.name()"), "enum");
    CHECK(uint_value(eval_expr(&env, "Op::COUNT")) == 3u);
    CHECK(uint_value(eval_expr(&env, "Op::COUNT + 4")) == 7u);
    CHECK(uint_value(eval_expr(&env, "Op::PLUS")) == 7u);
    CHECK(uint_value(eval_expr(&env, "NotRotated::COUNT")) == 19u);
    all = eval_expr(&env, "NotRotated::ALL");
    CHECK(all.kind == MB_CVAL_ARRAY && all.v.arr.len == 19u);
    mb_const_env_free(&env);
    mb_arena_free_all(&arena);
}

static void check_utf8(MbConstEnv *env, const char *expression, const char *text)
{
    MbConstVal result = eval_expr(env, expression);
    check_variant(result, "Result", text == NULL ? "Err" : "Ok", 1u);
    if (text != NULL) {
        check_text(result.v.en.tuple_vals[0], text);
    }
}

static void test_const_eval_multicrate_scoping_and_mut_refs(void)
{
    static const char crates[] =
        "const blaze_pins__ARCHIVE_COUNT: usize = count_archives(b\"#rrxrr\");"
        "const fn blaze_pins__count_archives(bytes: &[u8]) -> usize {"
        "  let mut i = 0; let mut count = 0;"
        "  while i < bytes.len() { if at(bytes, i) == b'r' { count += 1; } i += 1; }"
        "  count"
        "}"
        "const fn blaze_pins__at(bytes: &[u8], i: usize) -> u8 { bytes[i] }"
        "fn other_crate__at(bytes: &[u8], i: usize) -> u8 { 0 }"
        "fn at(bytes: &[u8], i: usize) -> u8 { 0 }";
    MbArena arena;
    MbConstEnv env;
    MbStrBuf mutation;
    MbModule module;
    MbConstVal result, bytes;
    size_t old_capacity;

    mb_arena_init(&arena, 4096u);
    mb_const_env_init(&env, &arena, stderr);
    module = parse(&arena, "<merged-crates>", crates, sizeof crates - 1u);
    CHECK(module.item_count == 5u);
    CHECK(mb_const_env_register_module(&env, &module));
    /* Explicit registration keeps non-const collision candidates in the lookup table. */
    CHECK(mb_const_env_register_fn(&env, module.items[3]->name, module.items[3]));
    CHECK(mb_const_env_register_fn(&env, module.items[4]->name, module.items[4]));
    CHECK(uint_value(eval_const(&env, "blaze_pins__ARCHIVE_COUNT")) == 4u);

    mb_strbuf_init(&mutation);
    mb_strbuf_push_cstr(&mutation, "{ let mut x = 1u32; let mut array = [1u32, 2u32, 3u32, 4u32];"
                      " let r = &mut x; let slice = &mut array[1..3];");
    for (uint64_t i = 0; i < 320u; ++i) {
        mb_strbuf_push_cstr(&mutation, "let pad");
        mb_strbuf_push_u64(&mutation, i);
        mb_strbuf_push_cstr(&mutation, " = 0u32;");
    }
    mb_strbuf_push_cstr(&mutation, "*r += 10; slice[0] = 20; slice[1] += 30; (x, array) }");
    old_capacity = env.local_cap;
    CHECK(old_capacity < 320u);
    result = eval_expr(&env, mb_strbuf_as_str(&mutation).ptr);
    CHECK(env.local_cap > 320u);
    CHECK(uint_value(field(result, "0")) == 11u);
    bytes = field(result, "1");
    CHECK(bytes.kind == MB_CVAL_ARRAY && bytes.v.arr.len == 4u);
    CHECK(uint_value(bytes.v.arr.elems[0]) == 1u);
    CHECK(uint_value(bytes.v.arr.elems[1]) == 20u);
    CHECK(uint_value(bytes.v.arr.elems[2]) == 33u);
    CHECK(uint_value(bytes.v.arr.elems[3]) == 4u);
    mb_strbuf_free(&mutation);

    check_bytes(eval_expr(&env, "&b\"abcdef\"[1..4]"), "bcd", 3u);
    check_text(eval_expr(&env, "&\"hello world\"[6..=10]"), "world");
    check_bytes(eval_expr(&env, "&b\"xyz\"[..2]"), "xy", 2u);
    check_bytes(eval_expr(&env, "&b\"xyz\"[1..]"), "yz", 2u);
    check_utf8(&env, "core::str::from_utf8(b\"ASCII\")", "ASCII");
    check_utf8(&env, "core::str::from_utf8(b\"A\\xc2\\xa2\\xe2\\x82\\xac\\xf0\\x9f\\x98\\x80\")",
               "A\xc2\xa2\xe2\x82\xac\xf0\x9f\x98\x80");
    check_utf8(&env, "core::str::from_utf8(b\"\\xe2(\\xa1\")", NULL);
    check_utf8(&env, "core::str::from_utf8(b\"\\xc0\\xaf\")", NULL);
    check_utf8(&env, "core::str::from_utf8(b\"\\xed\\xa0\\x80\")", NULL);
    check_utf8(&env, "core::str::from_utf8(b\"\\xf0\\x9f\\x98\")", NULL);
    check_utf8(&env, "core::str::from_utf8(b\"\\xf4\\x90\\x80\\x80\")", NULL);

    check_bool(eval_expr(&env, "b'8'.is_ascii_digit()"), true);
    check_bool(eval_expr(&env, "b'x'.is_ascii_digit()"), false);
    check_bool(eval_expr(&env, "'9'.is_ascii_digit()"), true);
    check_bool(eval_expr(&env, "'x'.is_ascii_digit()"), false);
    bytes = eval_expr(&env, "0x12345678u32.to_le_bytes()");
    CHECK(bytes.kind == MB_CVAL_ARRAY && bytes.v.arr.len == 4u);
    CHECK(uint_value(bytes.v.arr.elems[0]) == 0x78u);
    CHECK(uint_value(bytes.v.arr.elems[1]) == 0x56u);
    CHECK(uint_value(bytes.v.arr.elems[2]) == 0x34u);
    CHECK(uint_value(bytes.v.arr.elems[3]) == 0x12u);
    CHECK(uint_value(eval_expr(&env, "u32::from_le_bytes([0x78u8, 0x56u8, 0x34u8, 0x12u8])")) == 0x12345678u);
    CHECK(uint_value(eval_expr(&env, "0x12345678u32.swap_bytes()")) == 0x78563412u);
    CHECK(uint_value(eval_expr(&env, "0x81u8.rotate_left(1)")) == 3u);
    CHECK(uint_value(eval_expr(&env, "17u32.next_power_of_two()")) == 32u);
    CHECK(uint_value(eval_expr(&env, "17u32.ilog2()")) == 4u);
    CHECK(uint_value(eval_expr(&env, "3u8.abs_diff(20)")) == 17u);
    CHECK(uint_value(eval_expr(&env, "match 9 { ..=9 => 1, 10.. => 2 }")) == 1u);
    CHECK(uint_value(eval_expr(&env, "match 10 { ..=9 => 1, 10.. => 2 }")) == 2u);
    mb_const_env_free(&env);
    mb_arena_free_all(&arena);
}

int main(void)
{
    RUN(test_macro_expand_real_blaze_pins);
    RUN(test_macro_expand_new_builtins);
    RUN(test_const_eval_real_blaze_pins);
    RUN(test_const_eval_real_blaze_git_fetch_oid);
    RUN(test_const_eval_cluster7_surface_and_lir);
    RUN(test_const_eval_multicrate_scoping_and_mut_refs);
    (void)printf("%u tests passed, %u checks passed\n", tests, checks);
    return EXIT_SUCCESS;
}
