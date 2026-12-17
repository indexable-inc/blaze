#define _POSIX_C_SOURCE 200809L

#include "../src/diag.h"

#include <assert.h>
#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

#ifndef MB_DIAG_TEMP_PREFIX
#define MB_DIAG_TEMP_PREFIX "/tmp/mblaze"
#endif

static void expect_key(const char *msg, const char *expected) {
    char key[MB_DIAG_KEY_CAP];
    mb_diag_normalize(msg, key, sizeof(key));
    if (strcmp(key, expected) != 0) {
        (void)fprintf(stderr, "normalize: expected <%s>, got <%s>\n", expected, key);
        abort();
    }
}

static void test_normalize(void) {
    expect_key("expected 'fn' or ';', found 'my_name'",
               "expected 'fn' or ';', found '<ident>'");
    expect_key("expected '}' or '=>', found '::'",
               "expected '}' or '=>', found '::'");
    expect_key("unknown type 'Buffer' in 'Self::Assoc' and 'Option'",
               "unknown type '<ident>' in 'Self::Assoc' and 'Option'");
    expect_key("can't emit variant 123 of enum 'Packet' (tag 0xA2)",
               "can't emit variant <num> of enum '<ident>' (tag <num>)");
    expect_key("macro 'pair' doesn't accept 8 tokens near x8 _8 8u32 0xb_z",
               "macro '<ident>' doesn't accept <num> tokens near x8 _8 8u32 0xb_z");
    expect_key("expected '' or '_' or '{{' or '.N'",
               "expected '' or '_' or '{{' or '.N'");
}

static void capture(FILE *stream, char *out, size_t cap) {
    size_t n;
    assert(fflush(stream) == 0);
    assert(fseek(stream, 0L, SEEK_SET) == 0);
    n = fread(out, 1u, cap - 1u, stream);
    assert(!ferror(stream));
    assert(fgetc(stream) == EOF);
    out[n] = '\0';
}

static void test_sink(void) {
    MbDiagSink sink;
    FILE *grouped = tmpfile();
    FILE *jsonl = tmpfile();
    char out[8192];
    const char *unknown;
    const char *bad;
    const char *expected;
    const char *unexpected;

    assert(grouped != NULL && jsonl != NULL);
    assert(mb_diag_init(&sink, 0u, true, true));
    assert(sink.cap == 1u && sink.storage_cap == MB_DIAG_MAX_RECORDS);
    mb_diag_free(&sink);
    assert(mb_diag_init(&sink, 5u, true, true));
    mb_diag_set_active(&sink);
    assert(mb_diag_active() == &sink);
    assert(mb_diag_keep_going(&sink));
    assert(mb_diag_record(&sink, MB_DIAG_RESOLVE, "a.rs", 1u, 2u, "unknown type 'A'"));
    assert(!mb_diag_record(&sink, MB_DIAG_RESOLVE, "a.rs", 1u, 2u, "unknown type 'A'"));
    assert(mb_diag_record(&sink, MB_DIAG_RESOLVE, "a.rs", 3u, 2u, "unknown type 'B'"));
    assert(mb_diag_record(&sink, MB_DIAG_PARSE, "b.rs", 1u, 1u, "unexpected 'name'"));
    assert(mb_diag_record(&sink, MB_DIAG_PARSE, "b.rs", 2u, 1u, "expected '->'"));
    assert(mb_diag_record(&sink, MB_DIAG_LEX, "c\"\\.rs", 2u, 4u,
                          "bad \"\\\n\r\t\001"));
    assert(mb_diag_is_full(&sink) && !mb_diag_keep_going(&sink));
    assert(!mb_diag_record(&sink, MB_DIAG_EMIT, "a.rs", 5u, 1u, "overflow"));
    assert(sink.count == 5u && sink.total_seen == 6u);
    mb_diag_bump_budget(&sink, (size_t)-1);
    assert(sink.cap == MB_DIAG_MAX_RECORDS && mb_diag_keep_going(&sink));

    mb_diag_print_grouped(&sink, grouped);
    capture(grouped, out, sizeof(out));
    unknown = strstr(out, "unknown type '<ident>'");
    bad = strstr(out, "bad ");
    expected = strstr(out, "expected '->'");
    unexpected = strstr(out, "unexpected '<ident>'");
    assert(unknown != NULL && bad != NULL && expected != NULL && unexpected != NULL);
    assert(unknown < bad && bad < expected && expected < unexpected);
    assert(strstr(out, "a.rs:1") != NULL);
    assert(strstr(out, "unknown type 'A'") != NULL);

    mb_diag_print_jsonl(&sink, "a\tb", jsonl);
    capture(jsonl, out, sizeof(out));
    assert(strstr(out, "{\"crate\":\"a\\tb\",\"stage\":\"resolve\",\"file\":\"a.rs\","
                       "\"line\":1,\"col\":2,\"msg\":\"unknown type 'A'\","
                       "\"key\":\"unknown type '<ident>'\"}\n") != NULL);
    assert(strstr(out, "\"file\":\"c\\\"\\\\.rs\"") != NULL);
    assert(strstr(out, "\"msg\":\"bad \\\"\\\\\\n\\r\\t\\u0001\"") != NULL);
    assert(fclose(grouped) == 0);
    assert(fclose(jsonl) == 0);
    mb_diag_set_active(NULL);
    mb_diag_free(&sink);
    assert(mb_diag_active() == NULL);
}

static void test_long_identity(void) {
    MbDiagSink sink;
    char file[MB_DIAG_FILE_CAP + 2u];
    char msg[MB_DIAG_MSG_CAP + 2u];
    memset(file, 'a', sizeof(file) - 1u);
    file[sizeof(file) - 1u] = '\0';
    memset(msg, 'b', sizeof(msg) - 1u);
    msg[sizeof(msg) - 1u] = '\0';

    assert(mb_diag_init(&sink, 3u, true, true));
    assert(mb_diag_record(&sink, MB_DIAG_PARSE, file, 1u, 1u, msg));
    assert(!mb_diag_record(&sink, MB_DIAG_PARSE, file, 1u, 1u, msg));
    msg[sizeof(msg) - 2u] = 'c';
    assert(mb_diag_record(&sink, MB_DIAG_PARSE, file, 1u, 1u, msg));
    file[sizeof(file) - 2u] = 'd';
    assert(mb_diag_record(&sink, MB_DIAG_PARSE, file, 1u, 1u, msg));
    assert(sink.count == 3u && sink.total_seen == 3u);
    mb_diag_free(&sink);
}

static size_t occurrences(const char *haystack, const char *needle) {
    size_t count = 0u;
    size_t len = strlen(needle);
    while ((haystack = strstr(haystack, needle)) != NULL) {
        ++count;
        haystack += len;
    }
    return count;
}

static void expect_occurrences(const char *out, const char *needle, size_t expected) {
    size_t count = occurrences(out, needle);
    if (count != expected) {
        (void)fprintf(stderr, "expected %zu occurrences of <%s>, got %zu:\n%s",
                      expected, needle, count, out);
        abort();
    }
}

static void run_command(char *const args[], int expected_exit, char *out, size_t cap) {
    FILE *stderr_log = tmpfile();
    pid_t pid;
    pid_t waited;
    int status;

    assert(stderr_log != NULL);
    pid = fork();
    assert(pid >= 0);
    if (pid == 0) {
        if (dup2(fileno(stderr_log), STDERR_FILENO) < 0) _exit(126);
        (void)execvp(args[0], args);
        _exit(127);
    }
    do {
        waited = waitpid(pid, &status, 0);
    } while (waited < 0 && errno == EINTR);
    capture(stderr_log, out, cap);
    assert(fclose(stderr_log) == 0);
    assert(waited == pid);
    if (!WIFEXITED(status) || WEXITSTATUS(status) != expected_exit) {
        (void)fprintf(stderr, "%s: unexpected process status %d:\n%s", args[0], status, out);
        abort();
    }
    assert(strstr(out, "AddressSanitizer") == NULL);
    assert(strstr(out, "runtime error:") == NULL);
}

static void run_mblaze(char *mblaze, const char *source, char *const flags[],
                       char *out, size_t cap) {
    char path[] = MB_DIAG_TEMP_PREFIX "_diag_XXXXXX";
    char *args[9];
    size_t i = 0u;
    int src_fd = mkstemp(path);
    FILE *src;

    assert(src_fd >= 0);
    src = fdopen(src_fd, "w");
    assert(src != NULL);
    assert(fputs(source, src) >= 0);
    assert(fclose(src) == 0);
    args[0] = mblaze;
    for (; flags[i] != NULL; ++i) {
        assert(i + 3u < sizeof(args) / sizeof(args[0]));
        args[i + 1u] = flags[i];
    }
    args[i + 1u] = path;
    args[i + 2u] = NULL;
    run_command(args, 1, out, cap);
    assert(unlink(path) == 0);
}

static void test_compiler(char *mblaze) {
    const char *parse_bad =
        "fn a() { let x = ; }\n"
        "mod inner { const Y: i32 = ; }\n"
        "const Z: i32 = ;\n";
    const char *resolve_bad =
        "struct S;\n"
        "impl MissingTrait for S {}\n"
        "const X: MissingType = unresolved_const;\n"
        "const Y: i32 = missing_value;\n"
        "fn a() -> i32 { missing_first }\n"
        "fn b() -> i32 { missing_second }\n";
    char out[16384];

    run_mblaze(mblaze, parse_bad, (char *[]){NULL}, out, sizeof(out));
    expect_occurrences(out, "parse error:", 3u);

    run_mblaze(mblaze, parse_bad, (char *[]){"--max-errors", "1", NULL}, out, sizeof(out));
    expect_occurrences(out, "parse error:", 1u);

    run_mblaze(mblaze, parse_bad, (char *[]){"--group-errors", NULL}, out, sizeof(out));
    assert(strstr(out, "NORMALIZED ERROR PATTERN") != NULL);
    assert(strstr(out, "3 | parse |") != NULL);
    expect_occurrences(out, "parse error:", 0u);

    run_mblaze(mblaze, parse_bad, (char *[]){"--all-errors", "--keep-going",
                                           "--error-summary", NULL}, out, sizeof(out));
    assert(strstr(out, "NORMALIZED ERROR PATTERN") != NULL);
    assert(strstr(out, "3 | parse |") != NULL);
    expect_occurrences(out, "parse error:", 0u);

    run_mblaze(mblaze, parse_bad, (char *[]){"--jsonl-errors", NULL}, out, sizeof(out));
    expect_occurrences(out, "\"stage\":\"parse\"", 3u);
    assert(strstr(out, "\"line\":1,") != NULL);
    assert(strstr(out, "\"line\":2,") != NULL);
    assert(strstr(out, "\"line\":3,") != NULL);
    expect_occurrences(out, "parse error:", 0u);

    run_mblaze(mblaze, resolve_bad, (char *[]){"--jsonl-errors", NULL}, out, sizeof(out));
    expect_occurrences(out, "\"stage\":\"resolve\"", 5u);
    assert(strstr(out, "MissingTrait") != NULL);
    assert(strstr(out, "MissingType") != NULL);
    assert(strstr(out, "unresolved_const") == NULL);
    assert(strstr(out, "missing_value") != NULL);
    assert(strstr(out, "missing_first") != NULL);
    assert(strstr(out, "missing_second") != NULL);
    expect_occurrences(out, "resolve error:", 0u);
}

static void test_partial_c(char *mblaze) {
    const char *resolve_bad =
        "pub fn bad() -> i32 { missing_value }\n"
        "pub fn good() -> i32 { 42 }\n";
    char path[] = MB_DIAG_TEMP_PREFIX "_diag_c_XXXXXX";
    int fd = mkstemp(path);
    char out[65536];
    char *runtime_dir = access("tools/mblaze/runtime/mblaze_rt.h", R_OK) == 0
                            ? "tools/mblaze/runtime" : "runtime";
    char *clang_args[] = {"clang", "-std=c99", "-fsyntax-only", "-I", runtime_dir,
                          "-x", "c", path, NULL};
    FILE *generated;

    assert(fd >= 0);
    assert(close(fd) == 0);
    run_mblaze(mblaze, resolve_bad, (char *[]){"--lib", "-o", path, NULL}, out, sizeof(out));
    generated = fopen(path, "r");
    assert(generated != NULL);
    capture(generated, out, sizeof(out));
    assert(fclose(generated) == 0);
    assert(out[0] == '\0');

    run_mblaze(mblaze, resolve_bad, (char *[]){"--lib", "--emit-partial", "--max-errors",
                                             "1", "-o", path, NULL},
               out, sizeof(out));
    expect_occurrences(out, "resolve error:", 1u);
    assert(strstr(out, "missing_value") != NULL);
    generated = fopen(path, "r");
    assert(generated != NULL);
    capture(generated, out, sizeof(out));
    assert(fclose(generated) == 0);
    assert(strstr(out, "mb_fn_bad(void) {\n    abort();") != NULL);
    assert(strstr(out, "mb_fn_good(void) {") != NULL);
    run_command(clang_args, 0, out, sizeof(out));
    assert(unlink(path) == 0);
    assert(out[0] == '\0');
}

static void test_pipe_and_guard_diagnostics(char *mblaze) {
    const char *parse_bad =
        "fn duplicate() { 1 |> pair(_, _); }\n"
        "fn missing_semi() { step() |> pair(step(), _) next(); }\n"
        "fn missing_comma() { match 1 { 1 => step() |> pair(step(), _) _ => () } }\n"
        "fn second() { match 1 { _ if let 1 = 1 && let 2 = 3 => (), _ => () } }\n"
        "fn reordered() { match 1 { _ if false && let 1 = side() => (), _ => () } }\n";
    char out[16384];
    run_mblaze(mblaze, parse_bad, (char *[]){"--jsonl-errors", NULL}, out, sizeof(out));
    expect_occurrences(out, "\"stage\":\"parse\"", 5u);
    expect_occurrences(out, "\"msg\":\"expected ';' or '}' after expression", 1u);
    expect_occurrences(out, "\"msg\":\"expected ',' or '}' after match arm", 1u);
    expect_occurrences(out, "\"msg\":\"pipe target accepts only one placeholder\"", 1u);
    expect_occurrences(out, "\"msg\":\"Stage 0 requires let to be the first and only binding in a match guard\"", 2u);
}

static void test_argument_types(char *mblaze) {
    const char *resolve_bad =
        "fn immutable() { let option = None; option.get_or_insert(42u32); }\n"
        "fn immutable_index() { let options = [None; 2]; options[0].get_or_insert(42u32); }\n"
        "fn wrong_payload() { let mut option = Some(42u32); option.get_or_insert(true); }\n"
        "fn expecting_u32(_: u32) {}\n"
        "fn wrong_width() { expecting_u32(42u64); }\n"
        "fn wrong_error(r: Result<u32, u16>) -> Result<u32, u8> { r.or_else(|e: u8| Err(e)) }\n"
        "fn wrong_box_type() { core::hint::black_box::<u32>(1u8); }\n"
        "fn extra_box_type() { core::hint::black_box::<u8, u32>(1u8); }\n";
    char out[16384];

    run_mblaze(mblaze, resolve_bad, (char *[]){"--jsonl-errors", NULL}, out, sizeof(out));
    expect_occurrences(out, "\"stage\":\"resolve\"", 7u);
    expect_occurrences(out, "\"msg\":\"Result::or_else callback must accept the receiver's error type\"", 1u);
    expect_occurrences(out, "\"msg\":\"argument type mismatch in black_box\"", 1u);
    expect_occurrences(out, "\"msg\":\"black_box takes at most one type argument\"", 1u);
    expect_occurrences(out, "\"msg\":\"Option insertion requires a mutable receiver\"", 2u);
    expect_occurrences(out, "\"msg\":\"Option insertion requires a matching payload\"", 1u);
    expect_occurrences(out, "\"msg\":\"argument type mismatch in function call\"", 1u);
}

static void test_nonnull_unsized_arithmetic(char *mblaze) {
    const char *resolve_bad =
        "use core::ptr::NonNull;\n"
        "trait Value { fn get(&self) -> u8; }\n"
        "struct Wrapped<T: ?Sized> { data: T }\n"
        "fn slice(p: NonNull<[u8]>) { unsafe { p.add(1); } }\n"
        "fn object(p: NonNull<dyn Value>) { unsafe { p.sub(1); } }\n"
        "fn wrapper(p: NonNull<Wrapped<[u8]>>) { unsafe { p.offset(-1); } }\n";
    char out[16384];
    run_mblaze(mblaze, resolve_bad, (char *[]){"--jsonl-errors", NULL}, out, sizeof(out));
    expect_occurrences(out, "\"stage\":\"resolve\"", 3u);
    expect_occurrences(out, "\"msg\":\"NonNull element arithmetic requires a sized pointee type\"", 3u);
}

static void test_slice_pointer_types(char *mblaze) {
    const char *resolve_bad =
        "use core::ptr::NonNull;\n"
        "fn fat(_: *mut [u8]) {}\n"
        "fn thin(_: *mut &[u8]) {}\n"
        "fn wrong_fat(p: *mut &[u8]) { fat(p); }\n"
        "fn wrong_thin(p: *mut [u8]) { thin(p); }\n"
        "fn wrong_bound(a: *const [u8; 2]) { core::ptr::eq::<[u8; 2]>(a, a as *const [u8; 1]); }\n"
        "fn wrong_first(a: *const [u8; 2]) { core::ptr::eq::<[u8; 1]>(a, a as *const [u8; 1]); }\n"
        "fn inferred_bound(a: *const [u8; 2]) { core::ptr::eq(a, a as *const [u8; 1]); }\n"
        "mod left { pub trait Same { fn get(&self) -> u8; } }\n"
        "mod right { pub trait Same { fn get(&self) -> u8; } }\n"
        "fn wrong_trait(a: *const dyn left::Same, b: *const dyn right::Same) { core::ptr::eq(a, b); }\n"
        "fn address_target(a: *const [u8; 2]) { core::ptr::addr_eq::<[u8; 2], [u8; 1]>(a, a); }\n"
        "fn missing(p: NonNull<[u8]>) { let x = p.cast(); }\n"
        "fn inferred(p: NonNull<[u8]>) { let x: NonNull<u32> = p.cast(); }\n";
    char out[16384];
    run_mblaze(mblaze, resolve_bad, (char *[]){"--jsonl-errors", NULL}, out, sizeof(out));
    expect_occurrences(out, "\"stage\":\"resolve\"", 8u);
    expect_occurrences(out, "\"msg\":\"pointer comparison requires matching pointee types\"", 5u);
    expect_occurrences(out, "\"msg\":\"argument type mismatch in function call\"", 2u);
    expect_occurrences(out, "\"msg\":\"cannot infer destination type for NonNull::cast\"", 1u);
}

static void test_unwrap_or_default_obligations(char *mblaze) {
    const char *resolve_bad =
        "use core::ptr::NonNull;\n"
        "struct NoDefault(u8);\n"
        "fn pointer(x: Option<NonNull<u8>>) { x.unwrap_or_default(); }\n"
        "fn reference(x: Option<&u8>) { x.unwrap_or_default(); }\n"
        "fn array(x: Option<[NoDefault; 2]>) { x.unwrap_or_default(); }\n"
        "fn result(x: &Result<u32, String>) { x.unwrap_or_default(); }\n"
        "fn option(x: &mut Option<String>) { x.unwrap_or_default(); }\n";
    char out[16384];
    run_mblaze(mblaze, resolve_bad, (char *[]){"--jsonl-errors", NULL}, out, sizeof(out));
    expect_occurrences(out, "\"stage\":\"resolve\"", 5u);
    expect_occurrences(out, "\"msg\":\"no matching Default implementation\"", 3u);
    expect_occurrences(out, "\"msg\":\"unwrap_or_default cannot move a non-Copy value out of a borrowed receiver\"", 2u);
}

static void test_indexed_moves(char *mblaze) {
    const char *resolve_bad =
        "fn consume(x: Box<u32>) { drop(x); }\n"
        "fn explicit_drop(a: [Box<u32>; 2]) { drop(a[0]); drop(a); }\n"
        "fn binding(a: [Box<u32>; 2]) { let b = a[0]; drop(b); drop(a); }\n"
        "fn argument(a: [Box<u32>; 2]) { consume(a[0]); }\n"
        "fn slice(a: &mut [Box<u32>]) { let b = a[0]; drop(b); }\n"
        "fn field(a: [(Box<u32>, u32); 1]) { drop(a[0].0); }\n"
        "fn pattern(a: [Option<Box<u32>>; 1]) { if let Some(b) = a[0] { drop(b); } }\n"
        "fn receiver(a: [Option<Box<u32>>; 1]) { drop(a[0].unwrap()); }\n";
    char out[16384];
    run_mblaze(mblaze, resolve_bad, (char *[]){"--check", "--jsonl-errors", NULL},
               out, sizeof(out));
    expect_occurrences(out, "\"stage\":\"resolve\"", 7u);
    expect_occurrences(out, "\"msg\":\"cannot move out of an indexed place", 7u);
}

static void test_receiver_and_trait_obligations(char *mblaze) {
    const char *resolve_bad =
        "struct Item(u8);\n"
        "impl Drop for Item { fn drop(&mut self) {} }\n"
        "struct Owner { items: [Item; 2] }\n"
        "impl Drop for Owner { fn drop(&mut self) {} }\n"
        "fn fill(mut owner: Owner) { owner.items.fill(Item(0)); }\n"
        "fn cycle_owned() { core::iter::once(Item(1)).cycle(); }\n"
        "fn copy_owned(item: &Item) { core::iter::once(item).copied(); }\n"
        "fn copy_slice(items: &[Item]) { items.iter().copied(); }\n"
        "fn copy_option(item: &Item) { Some(item).copied(); }\n"
        "fn clone_owned(item: &Item) { core::iter::once(item).cloned(); }\n"
        "fn copy_mut_slice(x: & &mut [u8]) { core::iter::once(x).copied(); }\n"
        "fn clone_mut_slice(x: & &mut [u8]) { core::iter::once(x).cloned(); }\n"
        "fn require_clone<T: Clone>(value: T) {}\n"
        "fn bound_mut_slice(x: &mut [u8]) { require_clone(x); }\n"
        "fn direct(item: Item) { item.clone(); }\n"
        "fn direct_nested(item: Option<Item>) { item.clone(); }\n"
        "#[derive(Clone)] struct Token(u8);\n"
        "impl Drop for Token { fn drop(&mut self) {} }\n"
        "fn once() { let mut it = core::iter::once(Token(1)); it.next(); it.clone(); }\n"
        "fn array() { let mut it = [Token(1), Token(2)].into_iter(); it.next(); it.clone(); }\n"
        "fn repeat() { let mut it = core::iter::repeat_n(Token(1), 1); it.next(); it.clone(); }\n"
        "#[derive(Copy, Clone)] struct Nested(Item);\n"
        "fn clone_nested(x: &Nested) { core::iter::once(x).cloned(); }\n"
        "fn copy(mut owner: Owner, src: &[Item]) { owner.items.copy_from_slice(src); }\n"
        "fn within(mut owner: Owner) { owner.items.copy_within(0..1, 1); }\n"
        "fn not_range(mut a: [u8; 2]) { a.copy_within(1usize, 0); }\n"
        "fn narrow() { (0u16..300u16).contains(&5u8); }\n"
        "fn ref_len(a: u8, b: u8) { (&a..&b).len(); }\n"
        "fn ref_index(s: &[u8], a: usize, b: usize) { let r = &a..&b; let _ = &s[r]; }\n"
        "fn ref_inclusive(s: &[u8], a: usize, b: usize) { let r = &a..=&b; let _ = &s[r]; }\n"
        "fn ref_inline(s: &[u8], a: usize, b: usize) { let _ = &s[&a..&b]; }\n"
        "fn ref_next(a: u8, b: u8) { let mut r = &a..&b; r.next(); }\n"
        "fn ref_rev(a: u8, b: u8) { (&a..=&b).rev(); }\n"
        "fn ref_from(a: u8) { (&a..).into_iter(); }\n"
        "fn str_bound(s: &str) { (..\"z\").contains(&s); }\n"
        "struct Holder<'a> { bytes: &'a mut [u8] }\n"
        "fn slice(h: &Holder<'_>) { h.bytes.make_ascii_uppercase(); }\n"
        "fn scalar(x: &mut & &mut u8) { x.make_ascii_lowercase(); }\n"
        "fn raw(p: *const &mut u8) { unsafe { (*p).make_ascii_uppercase(); } }\n"
        "struct Key(u8);\n"
        "fn compare() { let mut it = core::iter::once(Key(1)).peekable(); it.next_if_eq(&Key(1)); }\n"
        "fn immutable() { let it = core::iter::once(1u8).peekable(); it.next_if_eq(&1u8); }\n"
        "fn invalid() -> impl Iterator<Item = u8> { return 42u32; }\n";
    char out[16384];
    run_mblaze(mblaze, resolve_bad, (char *[]){"--check", "--jsonl-errors", NULL},
               out, sizeof(out));
    expect_occurrences(out, "\"stage\":\"resolve\"", 33u);
    expect_occurrences(out, "does not implement trait 'Clone'", 1u);
    expect_occurrences(out, "\"msg\":\"clone requires a Clone implementation for", 5u);
    expect_occurrences(out, "\"msg\":\"copied requires Copy elements\"", 4u);
    expect_occurrences(out, "\"msg\":\"cloned requires an element Clone implementation\"", 3u);
    expect_occurrences(out, "\"msg\":\"cycle requires a Copy iterator\"", 1u);
    expect_occurrences(out, "\"msg\":\"slice method requires Clone elements 'fill'\"", 1u);
    expect_occurrences(out, "\"msg\":\"copy_within requires a usize range\"", 1u);
    expect_occurrences(out, "\"msg\":\"range contains argument type mismatch\"", 1u);
    expect_occurrences(out, "\"msg\":\"range len requires integer bounds\"", 1u);
    expect_occurrences(out, "\"msg\":\"index expression must have an unsigned integer type (e.g. usize)\"", 3u);
    expect_occurrences(out, "\"msg\":\"range iteration requires integer or char bounds\"", 3u);
    expect_occurrences(out, "\"msg\":\"range contains requires integer or char bounds or references to them\"", 1u);
    expect_occurrences(out, "\"msg\":\"cannot call '&mut self' method on immutable receiver 'make_ascii_uppercase'\"", 1u);
    expect_occurrences(out, "\"msg\":\"slice method requires Copy elements 'copy_from_slice'\"", 1u);
    expect_occurrences(out, "\"msg\":\"slice method requires Copy elements 'copy_within'\"", 1u);
    expect_occurrences(out, "\"msg\":\"mutable slice method requires a mutable receiver\"", 1u);
    expect_occurrences(out, "\"msg\":\"cannot call '&mut self' method on immutable receiver 'make_ascii_lowercase'\"", 1u);
    expect_occurrences(out, "\"msg\":\"next_if_eq requires PartialEq for 'Key'\"", 1u);
    expect_occurrences(out, "\"msg\":\"cannot call '&mut self' method on immutable receiver 'next_if_eq'\"", 1u);
    expect_occurrences(out, "\"msg\":\"type 'u32' does not implement trait 'Iterator'\"", 1u);
}

static void test_opaque_bounds(char *mblaze) {
    const char *bad =
        "fn chars(s: &str) -> impl ExactSizeIterator<Item = char> { s.chars() }\n"
        "fn endless() -> impl DoubleEndedIterator<Item = usize> { 0usize.. }\n"
        "fn repeat() -> impl DoubleEndedIterator<Item = u8> { core::iter::repeat_with(|| 1u8) }\n"
        "fn mapped() -> impl FusedIterator<Item = u8> { core::iter::once(1u8).map_while(|x| Some(x)) }\n"
        "fn nested() -> impl FusedIterator<Item = u8> { core::iter::once(2u8).map_while(|x| Some(x)).peekable() }\n"
        "fn fused() -> impl FusedIterator<Item = u8> { core::iter::once(3u8).map_while(|x| Some(x)).fuse() }\n"
        "trait Source { type Item; type Error; }\n"
        "struct Reader;\n"
        "impl Source for Reader { type Item = u8; type Error = u16; }\n"
        "fn wrong_item() -> impl Source<Item = u32> { Reader }\n"
        "fn wrong_error() -> impl Source<Item = u8, Error = u32> { Reader }\n";
    char out[8192];
    run_mblaze(mblaze, bad, (char *[]){"--check", "--jsonl-errors", NULL}, out, sizeof(out));
    expect_occurrences(out, "\"stage\":\"resolve\"", 7u);
    expect_occurrences(out, "does not implement trait 'ExactSizeIterator'", 1u);
    expect_occurrences(out, "does not implement trait 'DoubleEndedIterator'", 2u);
    expect_occurrences(out, "does not implement trait 'FusedIterator'", 2u);
    expect_occurrences(out, "opaque associated type 'Item' does not match declared type 'u32'", 1u);
    expect_occurrences(out, "opaque associated type 'Error' does not match declared type 'u32'", 1u);
}

static void test_deferred_assignment(char *mblaze) {
    /* x plus sixteen RHS locals exceeds the initial 16-local capacity. */
    const char *resolve_bad =
        "fn grow() -> u32 { let x; x = {\n"
        "let a0 = 0u32; let a1 = 1u32; let a2 = 2u32; let a3 = 3u32;\n"
        "let a4 = 4u32; let a5 = 5u32; let a6 = 6u32; let a7 = 7u32;\n"
        "let a8 = 8u32; let a9 = 9u32; let a10 = 10u32; let a11 = 11u32;\n"
        "let a12 = 12u32; let a13 = 13u32; let a14 = 14u32; let a15 = 15u32;\n"
        "a15 }; x }\n"
        "fn mismatch(b: bool) { let x; if b { x = 1u32; } else { x = true; } }\n";
    char out[16384];

    run_mblaze(mblaze, resolve_bad, (char *[]){"--check", "--jsonl-errors", NULL},
               out, sizeof(out));
    expect_occurrences(out, "\"stage\":\"resolve\"", 1u);
    expect_occurrences(out, "\"msg\":\"type mismatch in assignment\"", 1u);
}

static void test_drop_diagnostics(char *mblaze) {
    char out[4096];
    char deep[4096] =
        "struct D0 { n: u8 }\n"
        "impl Drop for D0 { fn drop(&mut self) {} }\n";
    size_t used = strlen(deep);
    for (unsigned i = 1u; i <= 66u; ++i) {
        int n = snprintf(deep + used, sizeof(deep) - used,
                         "struct D%u { n: D%u }\n", i, i - 1u);
        assert(n > 0 && (size_t)n < sizeof(deep) - used);
        used += (size_t)n;
    }
    const char tail[] = "fn main() { let x: D66; }\n";
    assert(sizeof(tail) <= sizeof(deep) - used);
    memcpy(deep + used, tail, sizeof(tail));
    run_mblaze(mblaze, deep, (char *[]){NULL}, out, sizeof(out));
    expect_occurrences(out, "emit error: drop analysis exceeded maximum type nesting depth (64)", 1u);

    const char *bad_move =
        "struct Child { n: u8 }\n"
        "impl Drop for Child { fn drop(&mut self) {} }\n"
        "struct Owner { child: Child }\n"
        "impl Drop for Owner { fn drop(&mut self) {} }\n"
        "fn main() { let x = Owner { child: Child { n: 1u8 } }; let y = x.child; }\n";
    run_mblaze(mblaze, bad_move, (char *[]){NULL}, out, sizeof(out));
    expect_occurrences(out, "emit error: cannot partially move a field from a type with Drop", 1u);

    char dependency[] = "writer=" MB_DIAG_TEMP_PREFIX "_writer_XXXXXX";
    char *path = dependency + strlen("writer=");
    int fd = mkstemp(path);
    assert(fd >= 0);
    FILE *writer = fdopen(fd, "w");
    assert(writer != NULL);
    assert(fputs(bad_move, writer) >= 0);
    assert(fclose(writer) == 0);
    run_mblaze(mblaze, "fn main() { writer::main(); }\n",
               (char *[]){"--extern", dependency, NULL}, out, sizeof(out));
    assert(unlink(path) == 0);
    assert(strncmp(out, path, strlen(path)) == 0);
    expect_occurrences(out, ":5:66: emit error: cannot partially move a field from a type with Drop", 1u);

    /* Token is neither Copy nor Drop. Its owner alone imposes the move restriction. */
    run_mblaze(mblaze,
               "struct Token(u32); struct Owner { token: Token }\n"
               "impl Drop for Owner { fn drop(&mut self) {} }\n"
               "fn take(owner: Owner) -> Token { match owner { Owner { token } => token } }\n",
               (char *[]){"--lib", NULL}, out, sizeof(out));
    expect_occurrences(out, "emit error: cannot move a field owned by a destructor or an enclosing binding", 1u);
    run_mblaze(mblaze,
               "struct Token(u32); struct Owner { token: Token }\n"
               "fn take(owner: &Owner) -> Token { match *owner { Owner { token } => token } }\n",
               (char *[]){"--lib", NULL}, out, sizeof(out));
    expect_occurrences(out, "emit error: cannot move a non-Copy field out of a borrowed value", 1u);
    run_mblaze(mblaze,
               "struct Token(u32);\n"
               "fn take(owner: &Token) -> Token { *owner }\n",
               (char *[]){"--lib", NULL}, out, sizeof(out));
    expect_occurrences(out, "emit error: cannot move a non-Copy field out of a borrowed value (dereferenced type 'Token')", 1u);
    run_mblaze(mblaze,
               "struct Token(u32);\n"
               "fn take(owner: *const Token) -> Token { unsafe { *owner } }\n",
               (char *[]){"--lib", NULL}, out, sizeof(out));
    expect_occurrences(out, "emit error: cannot move a non-Copy field out of a borrowed value", 1u);
    run_mblaze(mblaze,
               "struct Token(u32);\n"
               "fn take(owner: &Token) -> Token { match *owner { t => t } }\n",
               (char *[]){"--lib", NULL}, out, sizeof(out));
    expect_occurrences(out, "emit error: cannot move a non-Copy field out of a borrowed value", 1u);
    run_mblaze(mblaze,
               "struct Token(u32);\n"
               "fn take(owner: &Option<Token>) { if let Some(t) = *owner { drop(t); } }\n",
               (char *[]){"--lib", NULL}, out, sizeof(out));
    expect_occurrences(out, "emit error: cannot move a non-Copy field out of a borrowed value", 1u);
    run_mblaze(mblaze,
               "struct Token(u32); struct Owner { token: Token }\n"
               "fn take(owner: *const Owner) -> Token { unsafe { let Owner { token } = *owner; token } }\n",
               (char *[]){"--lib", NULL}, out, sizeof(out));
    expect_occurrences(out, "emit error: cannot move a non-Copy field out of a borrowed value", 1u);
    run_mblaze(mblaze,
               "struct Token(u32); struct Owner { token: Token }\n"
               "impl Drop for Owner { fn drop(&mut self) {} }\n"
               "fn take(owner: Owner) -> Token { match owner.token { t => t } }\n",
               (char *[]){"--lib", NULL}, out, sizeof(out));
    expect_occurrences(out, "emit error: cannot partially move a field from a type with Drop", 1u);
    run_mblaze(mblaze,
               "struct Token(u32); struct Owner { token: Option<Token> }\n"
               "fn take(owner: &Owner) { if let Some(t) = owner.token { drop(t); } }\n",
               (char *[]){"--lib", NULL}, out, sizeof(out));
    expect_occurrences(out, "emit error: cannot move a non-Copy field out of a borrowed value", 1u);
    run_mblaze(mblaze,
               "struct Token(u32); struct Owner { pair: (Token, u32) }\n"
               "fn take(owner: &Owner) -> Token { let (t, _) = owner.pair; t }\n",
               (char *[]){"--lib", NULL}, out, sizeof(out));
    expect_occurrences(out, "emit error: cannot move a non-Copy field out of a borrowed value", 1u);
    run_mblaze(mblaze,
               "struct Token(u32); struct Owner { token: Token }\n"
               "impl Drop for Owner { fn drop(&mut self) {} }\n"
               "fn take(owner: Owner) -> Token { owner.token }\n",
               (char *[]){"--lib", NULL}, out, sizeof(out));
    expect_occurrences(out, "emit error: cannot partially move a field from a type with Drop", 1u);
    run_mblaze(mblaze,
               "struct Token(u32); struct Owner { token: Token }\n"
               "fn take(owner: &Owner) -> Token { owner.token }\n",
               (char *[]){"--lib", NULL}, out, sizeof(out));
    expect_occurrences(out, "emit error: cannot move a non-Copy field out of a borrowed value", 1u);
    run_mblaze(mblaze,
               "struct Token(u32); struct Owner { token: Token }\n"
               "fn take(owner: *const Owner) -> Token { unsafe { (*owner).token } }\n",
               (char *[]){"--lib", NULL}, out, sizeof(out));
    expect_occurrences(out, "emit error: cannot move a non-Copy field out of a borrowed value", 1u);
}

static void test_integer_match_coverage(char *mblaze) {
    const char *resolve_bad =
        "fn gap(x: u32) -> u32 { match x { ..127 => 1, 128.. => 2 } }\n"
        "fn guarded(x: i128, g: bool) -> u32 { match x { ..0 if g => 1, 0.. => 2 } }\n"
        "fn pair(x: Option<u32>, n: usize) -> u32 { match (x,n) {\n"
        "    (Some(v),1) => v, (_,0) | (_,2..) => 0, (None,1) if n == 1 => 1 } }\n"
        "fn payload(x: Option<u32>, n: usize) -> u32 { match (x,n) {\n"
        "    (Some(0),1) => 1, (None,1) | (_,0) | (_,2..) => 0 } }\n"
        /* The two variants cover different tuple slots. [(None, Some(1))] is missing. */
        "fn crossed(xs: &[(Option<u8>, Option<u8>)]) -> u8 { match xs {\n"
        "    [] | [_, _, ..] => 0, [(Some(_), _)] | [(_, None)] => 1 } }\n";
    char out[16384];

    run_mblaze(mblaze, resolve_bad, (char *[]){"--jsonl-errors", NULL}, out, sizeof(out));
    expect_occurrences(out, "\"stage\":\"resolve\"", 5u);
    expect_occurrences(out, "\"msg\":\"non-exhaustive match", 5u);
}

int main(int argc, char **argv) {
    char *mblaze = argc > 1 ? argv[1] : "/tmp/mblaze";
    test_normalize();
    test_sink();
    test_long_identity();
    test_compiler(mblaze);
    test_pipe_and_guard_diagnostics(mblaze);
    test_partial_c(mblaze);
    test_integer_match_coverage(mblaze);
    test_argument_types(mblaze);
    test_slice_pointer_types(mblaze);
    test_nonnull_unsized_arithmetic(mblaze);
    test_unwrap_or_default_obligations(mblaze);
    test_indexed_moves(mblaze);
    test_receiver_and_trait_obligations(mblaze);
    test_opaque_bounds(mblaze);
    test_deferred_assignment(mblaze);
    test_drop_diagnostics(mblaze);
    (void)puts("mblaze diagnostic tests passed");
    return 0;
}
