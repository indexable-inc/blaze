//! TOML 1.1's forms read and lowered, its refusals with offsets, the bounds, the forms Cargo's
//! manifests use (this workspace's own root manifest among them), the writer's exact text, the
//! editor's exact text for the edits blaze-new makes, and two properties (write then read gives
//! the value back; an edit inserts only its own bytes and reads back as the value set) with a
//! planted-bug control, its plant a [`TomlPlant`] passed to [`Document::parse_in_planted`]
//! (D165). Every cap of [`Limits`] is drawn down to its smallest legal value and must refuse
//! exactly what passes it.

use core::fmt;

use blaze_data::{Int, Map, Value};
use blaze_own::text::{format, format_into};
use blaze_own::{Alloc, BrandedAlloc, LinearGuard, String, cap};
use blaze_sim::{Broken, Config, NoPlant, Planted, Point, Tape};

use crate::{
    Datetime, Document, DocumentOptions, Edit, EditWhat, Error, Expected, Kind, Limits, MOST_KEY_PARTS, Origin,
    StringForm, TomlPlant, Unwritable, What, write_document, write_dotted_key, write_inline, write_string,
    write_string_in_form,
};

type TestString = String<Alloc<'static>>;

/// The test's allocator (D102): the process heap's handle, never `Global`.
fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

#[track_caller]
fn ok<#[blaze::linear] T, E: fmt::Debug>(result: Result<T, E>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("unexpected error: {error:?}"),
    }
}

#[track_caller]
fn some<T>(value: Option<T>) -> T {
    let Some(value) = value else { panic!("expected a value") };
    value
}

#[track_caller]
fn err<T, E>(result: Result<T, E>) -> E {
    let Err(error) = result else { panic!("expected an error") };
    error
}

fn repeated(part: &str, count: usize) -> TestString {
    let mut text = String::new_in(heap());
    text.extend(core::iter::repeat_n(part, count));
    text
}

fn with_doc<R>(text: &str, f: impl for<'id> FnOnce(&Document<'_, 'id>) -> R) -> R {
    match Document::with_parsed(text, Limits::CARGO, heap(), f) {
        Ok(value) => value,
        Err(error) => panic!("{text:?}: {}", error.display(text)),
    }
}

fn lower(text: &str) -> Value<Alloc<'static>> {
    with_doc(text, |doc| doc.to_value_in(heap()))
}

fn refused(text: &str) -> Error {
    refused_in(text, Limits::CARGO)
}

fn refused_in(text: &str, limits: Limits) -> Error {
    // A depth regression must not recursively format the entire accepted tree.
    err(Document::with_parsed(text, limits, heap(), |_| ()))
}

#[test]
fn long_headers_preserve_list_order_and_array_depth() {
    for key in [repeated("x", 128), repeated("x", 129)] {
        let text = format(heap(), format_args!("{key} = [{{ n = 1 }}, {{ n = 2 }}, {{ n = 3 }}]"));
        let value = lower(&text);
        let mut out = String::new_in(heap());
        ok(write_document(some(value.as_map()), &mut out, DocumentOptions::CARGO));
        assert_eq!(out.as_str().matches(key.as_str()).count(), 3);
        assert_eq!(lower(out.as_str()), value);

        let depth = Limits::CARGO.most_depth;
        let text = format(heap(), format_args!("[{key}]\na = {}1{}\n", repeated("[", depth), repeated("]", depth)));
        let value = lower(&text);
        let mut out = String::new_in(heap());
        ok(write_document(some(value.as_map()), &mut out, DocumentOptions::CARGO));
        assert_eq!(lower(out.as_str()), value);
    }
}

#[test]
fn inline_insert_cannot_use_a_removed_entry_as_its_separator_anchor() {
    with_doc("a = { x = 1 # comment\n}", |doc| {
        let table = some(doc.root().get("a"));
        let mut edit = Edit::new_in(doc, heap());
        ok(edit.remove(some(table.get("x"))));
        ok(edit.set(table, "y", &Value::from_in(&2, heap())));
        assert!(matches!(err(edit.finish()).what, EditWhat::Overlap { .. }));
    });
}

#[test]
fn edit_rejects_duplicate_definitions_and_split_scalars() {
    with_doc("[a]\n", |doc| {
        let table = some(doc.root().get("a"));
        let mut edit = Edit::new_in(doc, heap());
        ok(edit.remove(table));
        ok(edit.set(table, "", &Value::from_in(&2, heap())));
        assert!(matches!(err(edit.finish()).what, EditWhat::Overlap { at: 0 }));
    });
    with_doc("[a]\n[b]\nx = 1\n", |doc| {
        let table = some(doc.root().get("b"));
        let mut edit = Edit::new_in(doc, heap());
        ok(edit.remove(table));
        ok(edit.set(table, "y", &Value::from_in(&2, heap())));
        assert!(matches!(err(edit.finish()).what, EditWhat::Overlap { .. }));
    });
    with_doc("a = { x = 1 }\nb = [# note\n]", |doc| {
        for table in [doc.root(), some(doc.root().get("a"))] {
            let mut edit = Edit::new_in(doc, heap());
            for key in ["é", "z", "é"] {
                ok(edit.set(table, key, &Value::from_in(&1, heap())));
            }
            assert!(matches!(err(edit.finish()).what, EditWhat::Overlap { .. }));
        }
        let mut edit = Edit::new_in(doc, heap());
        for _ in 0..2 {
            ok(edit.push(some(doc.root().get("b")), &Value::from_in(&1, heap())));
        }
        assert!(matches!(err(edit.finish()).what, EditWhat::Overlap { .. }));
    });
    ok(Document::with_parsed_planted("x = 1 # é", Limits::CARGO, heap(), TomlPlant::BodyEndShort, |doc| {
        let mut edit = Edit::new_in(doc, heap());
        ok(edit.set(doc.root(), "y", &Value::from_in(&2, heap())));
        assert!(matches!(err(edit.finish()).what, EditWhat::Overlap { .. }));
    }));
}

#[test]
fn every_form_reads_and_lowers() {
    let text = r#"
# a comment
title = "TOML" # after a value
num = [0x1F, 0o17, 0b101, -17, +5, 1_000, 0, -0]
fl = [1.5, -2e3, 6.626e-34, inf, -inf, 1e1_0]
s = ['lit\n', """
multi \
   line""", '''raw
''', "\u00e9\U0001F600", """two "" quotes"""""]
dotted.a.b = true
dotted . a . c = false
"quoted key" = 1
'' = "empty key"
arr = [
  1, # one
  2,
]
inl = { x = 1, y.z = [] }

[server]
host = "x"

[server.alpha]
ip = "10.0.0.1"

[[products]]
name = "a"

[[products]]
name = "b"
sub.x = 1

[products.more]
k = 2
"#;
    let flags = Value::record(heap()).field("b", &true).field("c", &false).build();
    let inl = Value::record(heap())
        .field("x", &1)
        .entry("y", Value::record(heap()).entry("z", Value::empty_array(heap())).build())
        .build();
    let server = Value::record(heap())
        .field("host", "x")
        .entry("alpha", Value::record(heap()).field("ip", "10.0.0.1").build())
        .build();
    let products = Value::array(heap())
        .value(Value::record(heap()).field("name", "a").build())
        .value(
            Value::record(heap())
                .field("name", "b")
                .entry("sub", Value::record(heap()).field("x", &1).build())
                .entry("more", Value::record(heap()).field("k", &2).build())
                .build(),
        )
        .build();
    let expected = Value::record(heap())
        .field("title", "TOML")
        .field("num", &[31i64, 15, 5, -17, 5, 1000, 0, 0])
        .field("fl", &[1.5f64, -2000.0, 6.626e-34, f64::INFINITY, f64::NEG_INFINITY, 1e10])
        .field("s", &["lit\\n", "multi line", "raw\n", "\u{e9}\u{1F600}", "two \"\" quotes\"\""])
        .entry("dotted", Value::record(heap()).entry("a", flags).build())
        .field("quoted key", &1)
        .field("", "empty key")
        .field("arr", &[1, 2])
        .entry("inl", inl)
        .entry("server", server)
        .entry("products", products)
        .build();
    assert_eq!(lower(text), expected);
    with_doc(text, |doc| {
        assert!(doc.root().children().map(|item| item.key()).take(3).eq(["title", "num", "fl"]), "the text's order");
    });
    assert_eq!(lower("n = nan").get("n").and_then(Value::as_f64).map(f64::is_nan), Some(true));
    assert_eq!(
        lower("a = 9223372036854775807\nb = -9223372036854775808"),
        Value::record(heap()).field("a", &i64::MAX).field("b", &i64::MIN).build()
    );
    assert_eq!(lower(""), Value::empty_object(heap()));
    assert_eq!(lower("a = 1\r\nb = 2\r\n"), Value::record(heap()).field("a", &1).field("b", &2).build(), "CRLF");
    let b = Value::record(heap()).field("c", &1).build();
    let a = Value::record(heap()).entry("b", b).field("d", &2).build();
    assert_eq!(lower("[a.b]\nc = 1\n[a]\nd = 2"), Value::record(heap()).entry("a", a).build(), "implicit, then defined");
}

#[test]
fn datetimes_are_typed_and_checked() {
    with_doc(
        "odt = 1979-05-27T07:32:00.999999-07:00\nz = 1979-05-27 07:32:00Z\nld = 2024-02-29\nlt = 00:32:00.5\nldt = 1979-05-27t07:32:60",
        |doc| {
            with alloc = heap() {
                let mut shown = cap::Vec::new();
                shown.extend_from_iter(doc.root().children().map(|item| format(heap(), format_args!("{}", some(item.as_datetime())))));
                assert_eq!(
                    shown.as_slice(),
                    ["1979-05-27T07:32:00.999999-07:00", "1979-05-27T07:32:00Z", "2024-02-29", "00:32:00.5", "1979-05-27T07:32:60"]
                );
                shown.free();
            }
            assert_eq!(some(doc.root().get("ld")).kind(), Kind::Datetime);
            assert_eq!(doc.to_value_in(heap()).get("lt"), Some(&Value::text("00:32:00.5", heap())), "lowered as RFC 3339 text");
        },
    );
    assert_eq!(refused("a = 2026-02-29"), Error { at: 4, what: What::NoSuchDatetime });
    assert_eq!(refused("a = 2026-04-31"), Error { at: 4, what: What::NoSuchDatetime });
    assert_eq!(refused("a = 24:00:00"), Error { at: 4, what: What::NoSuchDatetime });
    for text in ["a = 1900-02-29", "a = 2000-02-29T12:00:00+24:00", "a = 2000-02-29T12:00:00-00:60"] {
        assert_eq!(refused(text), Error { at: 4, what: What::NoSuchDatetime });
    }
    assert_eq!(
        lower("a = 2000-02-29t23:59:59.9999999999z"),
        Value::record(heap()).field("a", "2000-02-29T23:59:59.999999999Z").build()
    );
    assert_eq!(refused("a = 1979-05-27T07:3"), Error { at: 19, what: What::End { expected: Expected::DatetimePart } });
}

#[test]
fn refusals_name_the_byte_and_the_first_place() {
    let cases: &[(&str, Error)] = &[
        ("a = 1\na = 2", Error { at: 6, what: What::Duplicate { first: 0 } }),
        ("[a]\n[a]", Error { at: 5, what: What::Redefined { first: 1 } }),
        ("a.b = 1\n[a]", Error { at: 9, what: What::Redefined { first: 0 } }),
        ("[a.b]\n[a]\n[a]", Error { at: 11, what: What::Redefined { first: 1 } }),
        ("[a]\nb.c = 1\n[a.b]", Error { at: 15, what: What::Redefined { first: 4 } }),
        ("a = {}\n[a.b]", Error { at: 8, what: What::Closed { first: 0 } }),
        ("a = { b = 1 }\na.c = 2", Error { at: 14, what: What::Closed { first: 0 } }),
        ("a={b={},\"\\u0062\".c=1}", Error { at: 8, what: What::Closed { first: 3 } }),
        ("[a.b]\n[a.\"\\u0062\"]", Error { at: 9, what: What::Redefined { first: 3 } }),
        ("a = [1]\n[[a]]", Error { at: 10, what: What::NotAnArrayOfTables { first: 0 } }),
        ("a = 1\na.b = 2", Error { at: 6, what: What::NotATable { first: 0 } }),
        ("a = 1\nb", Error { at: 7, what: What::End { expected: Expected::Equals } }),
        ("a = 1 b", Error { at: 6, what: What::Unexpected { found: 'b', expected: Expected::EndOfLine } }),
        ("a = { , }", Error { at: 6, what: What::Unexpected { found: ',', expected: Expected::Key } }),
        ("a = { b = 1,, }", Error { at: 12, what: What::Unexpected { found: ',', expected: Expected::Key } }),
        ("a = {\n x = 1\n y = 2 }", Error { at: 14, what: What::Unexpected { found: 'y', expected: Expected::CommaOrEndInline } }),
        ("a = 07:32.5", Error { at: 9, what: What::Unexpected { found: '.', expected: Expected::EndOfLine } }),
        ("a = \"\\x4\"", Error { at: 8, what: What::Unexpected { found: '"', expected: Expected::Hex } }),
        ("a = [1 2]", Error { at: 7, what: What::Unexpected { found: '2', expected: Expected::CommaOrEndArray } }),
        ("[a", Error { at: 2, what: What::End { expected: Expected::CloseHeader } }),
        ("[[a]", Error { at: 3, what: What::Unexpected { found: ']', expected: Expected::CloseArrayHeader } }),
        ("a = 01", Error { at: 4, what: What::LeadingZero }),
        ("a = 1__2", Error { at: 5, what: What::Underscore }),
        ("a = 1_", Error { at: 5, what: What::Underscore }),
        ("a = 1.", Error { at: 6, what: What::End { expected: Expected::Digit } }),
        ("a = .5", Error { at: 4, what: What::Unexpected { found: '.', expected: Expected::Value } }),
        ("a = 9223372036854775808", Error { at: 4, what: What::IntegerOutOfRange }),
        ("a = 0x8000000000000000", Error { at: 4, what: What::IntegerOutOfRange }),
        ("a = 1e400", Error { at: 4, what: What::FloatOutOfRange }),
        ("a = \"\\q\"", Error { at: 6, what: What::BadEscape { found: 'q' } }),
        ("a = \"\"\"\\\tx\"\"\"", Error { at: 8, what: What::BadEscape { found: '\t' } }),
        ("a = \"\\uD800\"", Error { at: 5, what: What::NotAScalar { value: 0xD800 } }),
        ("a = \"\\U00110000\"", Error { at: 5, what: What::NotAScalar { value: 0x110000 } }),
        ("\"x\0\"=1", Error { at: 2, what: What::Control { ch: '\0' } }),
        ("a = \"x\ny\"", Error { at: 6, what: What::Control { ch: '\n' } }),
        ("a = 'x\u{7f}'", Error { at: 6, what: What::Control { ch: '\u{7f}' } }),
        ("a = \"x", Error { at: 6, what: What::End { expected: Expected::Quote } }),
        ("a = 1\r", Error { at: 5, what: What::BareCarriageReturn }),
        ("# \u{1}", Error { at: 2, what: What::Control { ch: '\u{1}' } }),
        ("a = tru", Error { at: 7, what: What::End { expected: Expected::Value } }),
        ("= 1", Error { at: 0, what: What::Unexpected { found: '=', expected: Expected::Key } }),
    ];
    for (text, error) in cases {
        assert_eq!(refused(text), *error, "{text:?}");
    }
    let error = refused("a = 1\n\n  b = 1\n  b = 2");
    assert_eq!(error.line_col("a = 1\n\n  b = 1\n  b = 2"), (4, 3));
    assert_eq!(
        format(heap(), format_args!("{}", error.display("a = 1\n\n  b = 1\n  b = 2"))),
        "line 4, column 3: the key is already defined at byte 9"
    );
}

/// What TOML 1.1 added to 1.0, all of which Cargo reads: an inline table over several lines
/// with comments and a trailing comma, `\e` and `\xHH`, and a time without seconds. The first
/// text is the manifest from #2615 that `cargo check` accepted and `blaze check` refused.
#[test]
fn toml_1_1_forms_read() {
    let text = "[package.metadata]\nexample = {\n    enabled = true, # why\n    nested = { a = 1,\n      b = [1, 2], },\n}\nafter = 1\n";
    let nested = Value::record(heap()).field("a", &1).field("b", &[1, 2]).build();
    let example = Value::record(heap()).field("enabled", &true).entry("nested", nested).build();
    let metadata = Value::record(heap()).entry("example", example).field("after", &1).build();
    let package = Value::record(heap()).entry("metadata", metadata).build();
    assert_eq!(lower(text), Value::record(heap()).entry("package", package).build());
    assert_eq!(
        lower("a = {\n}\nb = { # c\n x = 1 # d\n , y = 2 }"),
        Value::record(heap())
            .entry("a", Value::empty_object(heap()))
            .entry("b", Value::record(heap()).field("x", &1).field("y", &2).build())
            .build()
    );
    with_doc(text, |doc| {
        let example = some(doc.root().get("package").and_then(|p| p.get("metadata")).and_then(|m| m.get("example")));
        assert_eq!(
            &text[example.span()],
            "{\n    enabled = true, # why\n    nested = { a = 1,\n      b = [1, 2], },\n}",
            "the span is the table"
        );
    });
    assert_eq!(
        lower("s = \"a\\eb\\x41\\xe9\"\n\"k\\x2d\\e\" = \"\"\"\n\\e\\x7a\"\"\""),
        Value::record(heap()).field("s", "a\u{1b}bA\u{e9}").field("k-\u{1b}", "\u{1b}z").build()
    );
    with_doc("lt = 07:32\nldt = 1979-05-27T07:32\nodt = 1979-05-27 07:32Z\noff = 1979-05-27T07:32+05:30", |doc| {
        with alloc = heap() {
            let mut shown = cap::Vec::new();
            shown.extend_from_iter(doc.root().children().map(|item| format(heap(), format_args!("{}", some(item.as_datetime())))));
            assert_eq!(shown.as_slice(), ["07:32:00", "1979-05-27T07:32:00", "1979-05-27T07:32:00Z", "1979-05-27T07:32:00+05:30"]);
            shown.free();
        }
    });
}

/// The editor in a TOML 1.1 inline table: which comma goes, and where an entry is added, is
/// read from the text, so every result is TOML and keeps its comments.
#[test]
fn edits_keep_a_toml_1_1_inline_table() {
    let set = |text: &str| edited(text, |doc, e| ok(e.set(some(doc.root().get("a")), "k", &Value::from_in(&3, heap()))));
    let removed = |text: &str, key: &str| edited(text, |doc, e| ok(e.remove(some(some(doc.root().get("a")).get(key)))));
    let cases: &[(TestString, &str)] = &[
        (removed("a = {\n  x = 1, # one\n  y = 2,\n}\n", "x"), "a = {\n  # one\n  y = 2,\n}\n"),
        (removed("a = { x = 1 # one\n  , y = 2 }\n", "x"), "a = {  # one\n  y = 2 }\n"),
        (removed("a = {\n  x = 1, # one\n  y = 2,\n}\n", "y"), "a = {\n  x = 1, # one\n  \n}\n"),
        (removed("a = { x = 1, # one\n  y = 2\n}\n", "y"), "a = { x = 1 # one\n\n}\n"),
        (removed("a = { x = 1, }\n", "x"), "a = { }\n"),
        // An entry of a dotted table stands between `x` and its next sibling `y`.
        (removed("a = { b.c = 1, x = 2, b.d = 3, y = 4 }\n", "x"), "a = { b.c = 1, b.d = 3, y = 4 }\n"),
        (removed("a = { b.c = 1, x = 2, b.d = [{ z = 3 }], y = 4 }\n", "y"), "a = { b.c = 1, x = 2, b.d = [{ z = 3 }] }\n"),
        (set("a = { b.c = 1, x = 2, b.d = [3] }\n"), "a = { b.c = 1, x = 2, b.d = [3], k = 3 }\n"),
        (set("a = {\n  x = 1, # one\n  y = 2,\n}\n"), "a = {\n  x = 1, # one\n  y = 2, k = 3,\n}\n"),
        (set("a = { x = 1 # c\n}\n"), "a = { x = 1, k = 3 # c\n}\n"),
        (set("a = {\n}\n"), "a = { k = 3 }\n"),
        // A comment in an empty multiline inline table, or beside its only entry, is preserved.
        (set("a = {\n  # note\n}\n"), "a = {\n  # note\nk = 3\n}\n"),
        (set("a = {\n  # note\n  }\n"), "a = {\n  # note\nk = 3\n  }\n"),
        (set("a = { # note\n}\n"), "a = { # note\nk = 3\n}\n"),
        (set("a = {# note\n}\n"), "a = {# note\nk = 3\n}\n"),
        (removed("a = { # note\n  x = 1\n}\n", "x"), "a = { # note\n  \n}\n"),
        (removed("a = { x = 1 # note\n}\n", "x"), "a = {  # note\n}\n"),
    ];
    for (out, want) in cases {
        assert_eq!(out, want);
        with_doc(out, |_| ());
    }
    let a = Value::record(heap()).field("k", &3).build();
    assert_eq!(lower(&set("a = {\n  # note\n}\n")), Value::record(heap()).entry("a", a).build());
    assert_eq!(
        edited("members = [\n  # note\n]\n", |doc, e| ok(e.push(some(doc.root().get("members")), &Value::text("z", heap())))),
        "members = [\n  # note\n\"z\"\n]\n"
    );
}

#[test]
fn exhausted_nodes_stop_before_scalar_decoding() {
    let limits = Limits { most_nodes: 2, ..Limits::CARGO };
    // The array or dotted parent takes the last slot. Even malformed payloads
    // must not reach the arena, datetime parser or numeric scanner.
    for text in ["a=[\"\\q\"]", "a=[2001-02-29]", "a.b=1e999"] {
        let at = if text.starts_with("a=[") { 3 } else { 4 };
        assert_eq!(refused_in(text, limits), Error { at, what: What::TooManyNodes { most: 2 } });
    }
    assert!(Document::with_parsed("a=[]", limits, heap(), |_| ()).is_ok());
}

#[test]
fn dotted_and_container_limits_apply_inside_headers_and_inline_values() {
    let limits = Limits { most_depth: 2, most_key_parts: 2, ..Limits::CARGO };
    assert!(Document::with_parsed("[[a.b]]\nx={y.z=[]}", limits, heap(), |_| ()).is_ok());
    for text in ["[[a.b.c]]", "[a.b.c]", "x=[{a.b.c=1}]"] {
        assert_eq!(refused_in(text, limits).what, What::KeyTooLong { most: 2 });
    }
    assert_eq!(refused_in("x={a.b=[{}]}", limits).what, What::TooDeep { most: 2 });
}

#[test]
fn decoded_paths_conflict_only_in_the_current_array_element() {
    let text = "[[a]]\nb.c=1\n[[a]]\nb.c=2\n\"\\u0062\".'c'=3";
    assert_eq!(refused(text).what, What::Duplicate { first: 20 });
    assert_eq!(refused("[[a]]\nb.c=1\n[a.b]").what, What::Redefined { first: 6 });
    assert_eq!(refused("[[a]]\nb={}\n[[a.b]]").what, What::NotAnArrayOfTables { first: 6 });
    assert_eq!(refused("[[a]]\nb=[]\n[a.b.c]").what, What::Closed { first: 6 });
}

#[test]
fn special_float_limits_count_the_sign() {
    for text in ["x=inf", "x=-inf", "x=+inf", "x=nan", "x=-nan", "x=+nan"] {
        let len = text.len() - 2;
        let mut limits = Limits { most_float_len: len, ..Limits::CARGO };
        assert!(Document::with_parsed(text, limits, heap(), |_| ()).is_ok());
        limits.most_float_len -= 1;
        assert_eq!(refused_in(text, limits), Error { at: 2, what: What::NumberTooLong { most: len - 1 } });
    }
}

#[test]
fn scalar_extremes_and_invalid_unicode_are_refused() {
    assert_eq!(refused("x=-1e+99999999999999999999").what, What::FloatOutOfRange);
    let long = format(heap(), format_args!("x=1e{}", repeated("9", Limits::CARGO.most_float_len)));
    assert_eq!(refused(&long).what, What::NumberTooLong { most: Limits::CARGO.most_float_len });
    assert_eq!(refused("x=0x1_0000_0000_0000_0000").what, What::IntegerOutOfRange);
    assert_eq!(refused("x=\"\\uDFFF\"").what, What::NotAScalar { value: 0xdfff });
    assert_eq!(refused("\"\\uD800\\uDC00\"=1").what, What::NotAScalar { value: 0xd800 });
    assert_eq!(refused("x='''a\u{1f}b'''").what, What::Control { ch: '\u{1f}' });
    assert_eq!(refused("x=2000-02-29T12:00-24:01").what, What::NoSuchDatetime);
}

#[test]
fn bounds_are_parameters_and_refused() {
    let limits = Limits { most_depth: 2, ..Limits::CARGO };
    assert!(Document::with_parsed("a = [[1]]", limits, heap(), |_| ()).is_ok());
    assert_eq!(refused_in("a = [[[1]]]", limits), Error { at: 6, what: What::TooDeep { most: 2 } });
    assert_eq!(refused_in("a = [{ b = [1] }]", limits), Error { at: 11, what: What::TooDeep { most: 2 } });
    let limits = Limits { most_nodes: 2, ..Limits::CARGO };
    assert_eq!(refused_in("a = 1\nb = 2", limits), Error { at: 10, what: What::TooManyNodes { most: 2 } });
    let limits = Limits { most_bytes: 4, ..Limits::CARGO };
    assert_eq!(refused_in("a = 1", limits), Error { at: 0, what: What::TooLarge { len: 5, most: 4 } });
    let long = format(heap(), format_args!("{}k", repeated("k.", MOST_KEY_PARTS)));
    assert_eq!(refused(&format(heap(), format_args!("{long} = 1"))).what, What::KeyTooLong { most: MOST_KEY_PARTS });
    let most = format(heap(), format_args!("{}k", repeated("k.", MOST_KEY_PARTS - 1)));
    assert!(Document::with_parsed(&format(heap(), format_args!("{most} = 1")), Limits::CARGO, heap(), |_| ()).is_ok());
}

#[test]
fn a_key_twice_is_refused_in_every_table_form() {
    assert_eq!(refused("a = { b = 1, b = 2 }").what, What::Duplicate { first: 6 });
    assert_eq!(refused("a = { b.c = 1, b.c = 2 }").what, What::Duplicate { first: 8 });
    assert_eq!(refused("[[t]]\nx = 1\nx = 2").what, What::Duplicate { first: 6 });
    assert_eq!(refused("[t]\n\"x\" = 1\n'x' = 2").what, What::Duplicate { first: 4 });
    // One key per element of an array of tables: the same key in the next element is no twice.
    assert!(Document::with_parsed("[[t]]\nx = 1\n[[t]]\nx = 2", Limits::CARGO, heap(), |_| ()).is_ok());
}

/// `n` levels, arrays and inline tables (key `k`) by turns, around a `1`, as the inline writer
/// lays them out.
fn nested_toml(n: usize) -> TestString {
    let mut text = String::new_in(heap());
    for i in 0..n {
        text.push_str(if i % 2 == 0 { "[" } else { "{ k = " });
    }
    text.push('1');
    for i in (0..n).rev() {
        text.push_str(if i % 2 == 0 { "]" } else { " }" });
    }
    text
}

#[test]
fn dotted_keys_multiply_inline_depth_without_recursing() {
    let limits = Limits::CARGO;
    let key = format(heap(), format_args!("{}z", repeated("k.", limits.most_key_parts - 1)));
    let open = format(heap(), format_args!("{{ {key} = "));
    let text = format(
        heap(),
        format_args!("a = {}1{}\n", repeated(open.as_str(), limits.most_depth), repeated(" }", limits.most_depth)),
    );
    with_doc(&text, |doc| {
        assert_eq!(doc.len(), 2 + limits.most_depth * limits.most_key_parts);
        let value = doc.to_value_in(heap());
        with alloc = heap() {
            let mut out = cap::String::new();
            ok(write_inline(some(value.get("a")), &mut out));
            assert_eq!(out.as_str().matches("{ ").count(), limits.most_depth * limits.most_key_parts);
            out.free();
        }
    });
}

#[test]
fn deep_nesting_reads_lowers_writes_and_drops_at_one_million_levels() {
    for (n, limits) in [(64, Limits::CARGO), (1_000_000, Limits { most_depth: 1_000_000, ..Limits::CARGO })] {
        let inner = nested_toml(n);
        let text = format(heap(), format_args!("a = {inner}\n"));
        let value = ok(Document::with_parsed(&text, limits, heap(), |doc| doc.to_value_in(heap())));
        with alloc = heap() {
            let mut out = cap::String::new();
            ok(write_inline(some(value.get("a")), &mut out));
            assert_eq!(out.as_str(), inner.as_str(), "write(lower(read(text))) is the text");
            out.free();
        }
        let mut document = String::new_in(heap());
        ok(write_document(some(value.as_map()), &mut document, DocumentOptions::CARGO));
        drop(value);
        let again = ok(Document::with_parsed(document.as_str(), limits, heap(), |doc| doc.to_map_in(heap())));
        with alloc = heap() {
            let mut out = cap::String::new();
            ok(write_inline(some(again.get("a")), &mut out));
            assert_eq!(out.as_str(), inner.as_str(), "the document written reads back the same");
            out.free();
        }
        drop(again);
        let past = format(heap(), format_args!("a = {}\n", nested_toml(n + 1)));
        assert_eq!(refused_in(&past, limits).what, What::TooDeep { most: n });
    }
}

#[test]
fn spans_are_the_text_as_written() {
    let text = "[package]\nname = \"x\" # c\n\"a b\".c = 'y'\n[dependencies]\nserde = { version = \"1\" }\n";
    with_doc(text, |doc| {
        let package = some(doc.root().get("package"));
        assert_eq!(&text[package.span()], "[package]");
        assert_eq!(package.origin(), Origin::Header);
        let name = some(package.get("name"));
        assert_eq!((&text[name.key_span()], &text[name.span()]), ("name", "\"x\""));
        assert_eq!(name.line_col(), (2, 8));
        let ab = some(package.get("a b"));
        assert_eq!((&text[ab.key_span()], ab.origin()), ("\"a b\"", Origin::Dotted));
        assert_eq!(some(ab.get("c")).as_str(), Some("y"));
        let serde = some(some(doc.root().get("dependencies")).get("serde"));
        assert_eq!((&text[serde.span()], serde.origin()), ("{ version = \"1\" }", Origin::Inline));
        assert_eq!(serde.parent().map(|p| p.key()), Some("dependencies"));
    });
}

#[test]
fn cargo_manifest_forms_read() {
    let text = r#"
[package]
name = "x"
version.workspace = true
edition = { workspace = true }

[target.'cfg(unix)'.dependencies]
libc = "0.2"

[target."cfg(target_os = \"macos\")".dependencies]
core-foundation = { version = "0.10", default-features = false, features = ["x"] }

[patch.'crates-io']
foo = { path = "../foo" }

[workspace.metadata.blaze]
strict = true

[profile.dev.package."*"]
opt-level = 3

[[bin]]
name = "a"
path = "src/a.rs"
"#;
    let v = lower(text);
    assert_eq!(v.get("package").and_then(|p| p.get("version")), Some(&Value::record(heap()).field("workspace", &true).build()));
    let targets = some(v.get("target").and_then(Value::as_map));
    assert!(targets.iter().map(|(k, _)| k).eq(["cfg(unix)", "cfg(target_os = \"macos\")"]));
    assert_eq!(
        v.get("profile").and_then(|p| p.get("dev")).and_then(|d| d.get("package")).and_then(|p| p.get("*")),
        Some(&Value::record(heap()).field("opt-level", &3).build())
    );
    let bin = Value::record(heap()).field("name", "a").field("path", "src/a.rs").build();
    assert_eq!(v.get("bin"), Some(&Value::array_from([bin], heap())));
    with_doc(text, |doc| {
        let edit = Edit::new_in(doc, heap());
        assert_eq!(ok(edit.finish()).as_str(), text, "no edits: byte for byte");
    });
}

#[test]
fn this_workspace_manifest_reads_and_round_trips_untouched() {
    let text = include_str!("../../../Cargo.toml");
    with_doc(text, |doc| {
        let members = some(doc.root().get("workspace").and_then(|w| w.get("members")));
        assert!(members.is_array() && !members.is_empty());
        assert_eq!(ok(Edit::new_in(doc, heap()).finish()).as_str(), text);
    });
}

fn edited(
    text: &str,
    edit: impl for<'d, 't, 'id> FnOnce(&'d Document<'t, 'id>, &mut Edit<'d, 't, 'id, Alloc<'static>>),
) -> TestString {
    let out = with_doc(text, |doc| {
        let mut e = Edit::new_in(doc, heap());
        edit(doc, &mut e);
        ok(e.finish())
    });
    with_doc(&out, |_| ());
    out
}

#[test]
fn members_are_added_in_every_layout() {
    let text = "[workspace]\nmembers = [\n    \"crates/a\",\n    \"crates/c\",\n]\nresolver = \"2\"\n";
    let out = edited(text, |doc, e| {
        let members = some(some(doc.root().get("workspace")).get("members"));
        ok(e.insert(members, 1, &Value::text("crates/b", heap())));
        ok(e.push(members, &Value::text("crates/d", heap())));
    });
    assert_eq!(
        out,
        "[workspace]\nmembers = [\n    \"crates/a\",\n    \"crates/b\",\n    \"crates/c\",\n    \"crates/d\",\n]\nresolver = \"2\"\n"
    );
    let push = |text: &str| {
        edited(text, |doc, e| {
            let members = some(doc.root().get("members"));
            ok(e.push(members, &Value::text("z", heap())));
        })
    };
    assert_eq!(push("members = [\"a\", \"b\"] # kept\n"), "members = [\"a\", \"b\", \"z\"] # kept\n");
    assert_eq!(push("members = [\"a\",]"), "members = [\"a\", \"z\",]");
    assert_eq!(push("members = []"), "members = [\"z\"]");
    assert_eq!(push("members = [\n  \"a\"\n]"), "members = [\n  \"a\",\n  \"z\"\n]");
    assert_eq!(push("members = [\n  \"a\", # one\n]"), "members = [\n  \"a\",\n  \"z\", # one\n]");
}

#[test]
fn set_keeps_every_other_byte() {
    let text = "# top\n[package]\nname = \"x\" # the name\n\n# deps\n[dependencies]\nserde = { version = \"1\" }\nempty = {}";
    let out = edited(text, |doc, e| {
        let root = doc.root();
        let package = some(root.get("package"));
        ok(e.set(package, "version", &Value::text("0.1.0", heap())));
        ok(e.set(package, "name", &Value::text("y", heap())));
        let deps = some(root.get("dependencies"));
        ok(e.set(some(deps.get("serde")), "features", &Value::from_in(&["derive"], heap())));
        ok(e.set(some(deps.get("empty")), "path", &Value::text("../e", heap())));
        ok(e.set(deps, "libc", &Value::text("0.2", heap())));
        ok(e.set(root, "cargo-features", &Value::empty_array(heap())));
    });
    assert_eq!(
        out,
        "cargo-features = []\n# top\n[package]\nname = \"y\" # the name\nversion = \"0.1.0\"\n\n# deps\n[dependencies]\n\
         serde = { version = \"1\", features = [\"derive\"] }\nempty = { path = \"../e\" }\nlibc = \"0.2\"\n"
    );
    assert_eq!(
        edited("[a]", |doc, e| ok(e.set(some(doc.root().get("a")), "k", &Value::from_in(&1, heap())))),
        "[a]\nk = 1\n"
    );
    assert_eq!(
        edited("[[bin]]\nname = \"a\"\n[[bin]]\nname = \"b\"\n", |doc, e| {
            let second = some(some(doc.root().get("bin")).at(1));
            ok(e.set(second, "test", &Value::from_in(&false, heap())));
        }),
        "[[bin]]\nname = \"a\"\n[[bin]]\nname = \"b\"\ntest = false\n"
    );
}

#[test]
fn strings_and_keys_are_spelled_as_cargo_spells_them() {
    let spelled = |text: &str| {
        let mut out = String::new_in(heap());
        write_string(text, &mut out);
        let line = format(heap(), format_args!("k = {}", out.as_str()));
        assert_eq!(lower(&line), Value::record(heap()).field("k", text).build(), "{line:?}");
        out
    };
    assert_eq!(spelled("plain"), "\"plain\"");
    assert_eq!(spelled("a\"b"), "'a\"b'");
    assert_eq!(spelled("C:\\x"), "'C:\\x'");
    assert_eq!(spelled("it's \"x\""), "\"\"\"it's \"x\"\"\"\"");
    assert_eq!(spelled("one\ntwo"), "\"\"\"\none\ntwo\"\"\"");
    assert_eq!(spelled("a\\b\nc"), "'''\na\\b\nc'''");
    assert_eq!(spelled("a\u{1}\t"), "\"a\\u0001\\t\"");
    assert_eq!(spelled("'''\"\"\"\n"), "\"\"\"\n'''\"\"\\\"\n\"\"\"");
    assert_eq!(spelled("\"\"\"'''\\"), "\"\\\"\\\"\\\"'''\\\\\"");
    assert_eq!(StringForm::of("a'b"), StringForm::Basic);
    assert!(StringForm::MultiLineLiteral.holds("''x''"));
    assert!(!StringForm::MultiLineLiteral.holds(&repeated("'", 256)));
    with alloc = heap() {
        let mut out = cap::String::new();
        let refused = write_string_in_form("a'b", StringForm::Literal, &mut out);
        assert_eq!(refused, Err(StringForm::Literal));
        assert!(out.is_empty());
        ok(write_string_in_form("a\nb", StringForm::MultiLineLiteral, &mut out));
        assert_eq!(out.as_str(), "'''\na\nb'''");
        out.free();
    }

    let key = |parts: &[&str]| with alloc = heap() {
        let mut out = cap::String::new();
        write_dotted_key(parts, &mut out);
        let line = format(heap(), format_args!("{} = 1", out.as_str()));
        let mut v = lower(&line);
        for part in parts {
            v = some(some(v.as_map()).get(part)).clone();
        }
        assert_eq!(v, Value::from_in(&1, heap()), "{line:?}");
        let key = String::from_str_in(out.as_str(), heap());
        out.free();
        key
    };
    assert_eq!(key(&["a-b_1"]), "a-b_1");
    assert_eq!(key(&["a b"]), "\"a b\"");
    assert_eq!(key(&["a\"b"]), "'a\"b'");
    assert_eq!(key(&["a\"'b"]), "\"a\\\"'b\"");
    assert_eq!(key(&["a\tb"]), "\"a\\tb\"");
    assert_eq!(key(&["target", "cfg(unix)", "x.y"]), "target.\"cfg(unix)\".\"x.y\"");
}

#[test]
fn remove_takes_its_own_bytes_and_keeps_every_other() {
    let removed = |text: &str, path: &[&str]| {
        edited(text, |doc, e| {
            let mut item = doc.root();
            for step in path {
                item = match step.parse::<usize>() {
                    Ok(index) => some(item.at(index)),
                    Err(_) => some(item.get(step)),
                };
            }
            ok(e.remove(item));
        })
    };
    let text = "# top\nname = \"x\" # the name\nedition = \"2024\"\n\n# deps\n[dependencies]\nserde = { version = \"1\", features = [\"derive\"] }\nlibc = \"0.2\"\n\n[dependencies.tokio]\nversion = \"1\"\n\n[dev-dependencies]\nx = 1\n";
    assert_eq!(
        removed(text, &["name"]),
        "# top\nedition = \"2024\"\n\n# deps\n[dependencies]\nserde = { version = \"1\", features = [\"derive\"] }\nlibc = \"0.2\"\n\n[dependencies.tokio]\nversion = \"1\"\n\n[dev-dependencies]\nx = 1\n"
    );
    assert_eq!(
        removed(text, &["dependencies"]),
        "# top\nname = \"x\" # the name\nedition = \"2024\"\n\n# deps\n\n\n[dev-dependencies]\nx = 1\n"
    );
    assert_eq!(
        removed(text, &["dependencies", "tokio"]),
        "# top\nname = \"x\" # the name\nedition = \"2024\"\n\n# deps\n[dependencies]\nserde = { version = \"1\", features = [\"derive\"] }\nlibc = \"0.2\"\n\n\n[dev-dependencies]\nx = 1\n"
    );
    let inline = "a = { x = 1, y = 2, z = 3 }\n";
    assert_eq!(removed(inline, &["a", "x"]), "a = { y = 2, z = 3 }\n");
    assert_eq!(removed(inline, &["a", "y"]), "a = { x = 1, z = 3 }\n");
    assert_eq!(removed(inline, &["a", "z"]), "a = { x = 1, y = 2 }\n");
    assert_eq!(removed("a = { x = 1 }\n", &["a", "x"]), "a = {}\n");
    assert_eq!(removed("a.b = 1\na.c = 2\nd = 3\n", &["a", "b"]), "a.c = 2\nd = 3\n");
    assert_eq!(removed("a.b = 1\nd = 3\na.c = 2\n", &["a"]), "d = 3\n");
    assert_eq!(removed("[a.b]\nx = 1\n[c]\n[a.d]\ny = 2\n", &["a"]), "[c]\n");
    let bins = "[[bin]]\nname = \"a\"\n[[bin]]\nname = \"b\"\n[lib]\n";
    assert_eq!(removed(bins, &["bin", "1"]), "[[bin]]\nname = \"a\"\n[lib]\n");
    assert_eq!(removed(bins, &["bin"]), "[lib]\n");

    with_doc("x = [1, 2]\ny = { a.b = 1 }\n", |doc| {
        let mut e = Edit::new_in(doc, heap());
        let what = |r: Result<(), crate::EditError<Alloc<'static>>>| err(r).what;
        let root = doc.root();
        assert!(matches!(what(e.remove(root)), EditWhat::NotEditable { origin: Origin::Header }));
        assert!(matches!(what(e.remove(some(some(root.get("x")).at(0)))), EditWhat::NotEditable { origin: Origin::Value }));
        let a = some(some(root.get("y")).get("a"));
        assert!(matches!(what(e.remove(a)), EditWhat::NotEditable { origin: Origin::Dotted }));
        assert!(matches!(what(e.remove(some(a.get("b")))), EditWhat::NotEditable { origin: Origin::Dotted }));
    });
}

#[test]
fn edits_with_no_one_place_are_refused() {
    let text = "a.b = 1\n[c.d]\n[[e]]\nf = [1]\n";
    BrandedAlloc::scope(heap(), |alloc| {
        let doc = LinearGuard::new(ok(Document::parse_in(text, Limits::CARGO, alloc)), |d| d.free(alloc));
        let root = doc.root();
        let mut e = Edit::new_in(&*doc, heap());
        let what = |r: Result<(), crate::EditError<Alloc<'static>>>| err(r).what;
        let one = Value::from_in(&1, heap());
        assert!(matches!(what(e.set(some(root.get("a")), "x", &one)), EditWhat::NotEditable { origin: Origin::Dotted }));
        assert!(matches!(what(e.set(some(root.get("c")), "x", &one)), EditWhat::NotEditable { origin: Origin::Implicit }));
        assert!(matches!(what(e.set(root, "a", &one)), EditWhat::IsATable));
        assert!(matches!(what(e.push(some(root.get("e")), &Value::empty_object(heap()))), EditWhat::NotEditable { origin: Origin::Header }));
        let f = some(root.get("e").and_then(|e| e.at(0)).and_then(|item| item.get("f")));
        assert!(matches!(what(e.insert(f, 2, &Value::from_in(&2, heap()))), EditWhat::Index { index: 2, len: 1 }));
        assert!(matches!(what(e.set(f, "x", &one)), EditWhat::NotATable { kind: Kind::Array }));
        assert!(matches!(what(e.push(f, &Value::from_in(&(), heap()))), EditWhat::Value(_)));
        let other = LinearGuard::new(ok(Document::parse_in("x = 1", Limits::CARGO, alloc)), |d| d.free(alloc));
        assert!(matches!(what(e.set(other.root(), "y", &one)), EditWhat::OtherDocument));
        ok(e.replace(f, &Value::from_in(&[2], heap())));
        ok(e.replace(f, &Value::from_in(&[3], heap())));
        assert!(matches!(err(e.finish()).what, EditWhat::Overlap { .. }));
    });
}

#[test]
fn the_writer_writes_cargo_layout() {
    let package = Value::record(heap()).field("name", "x").field("version", "0.1.0").build();
    let serde = Value::record(heap()).field("version", "1").field("features", &["derive"]).build();
    let dependencies = Value::record(heap()).entry("serde", serde).field("a b", "2").build();
    let blaze = Value::record(heap()).field("strict", &true).build();
    let metadata = Value::record(heap()).entry("blaze", blaze).build();
    let bins = ["a", "b"].map(|name| Value::record(heap()).field("name", name).build());
    let v = Value::record(heap())
        .entry("package", package)
        .entry("dependencies", dependencies)
        .entry("workspace", Value::record(heap()).entry("metadata", metadata).build())
        .entry("bin", Value::array_from(bins, heap()))
        .build_map();
    let mut out = String::new_in(heap());
    ok(write_document(&v, &mut out, DocumentOptions::CARGO));
    assert_eq!(
        out.as_str(),
        "[package]\nname = \"x\"\nversion = \"0.1.0\"\n\n[dependencies]\nserde = { version = \"1\", features = [\"derive\"] }\n\
         \"a b\" = \"2\"\n\n[workspace]\nmetadata = { blaze = { strict = true } }\n\n[[bin]]\nname = \"a\"\n\n[[bin]]\nname = \"b\"\n"
    );
    let deep = DocumentOptions { inline_from_depth: usize::MAX };
    let mut out = String::new_in(heap());
    let b = Value::record(heap()).field("c", &1).build();
    let map = Value::record(heap())
        .entry("a", Value::record(heap()).entry("b", b).build())
        .field("t", "\u{1}\"\\\u{7f}")
        .build_map();
    ok(write_document(&map, &mut out, deep));
    assert_eq!(out.as_str(), "t = \"\\u0001\\\"\\\\\\u007F\"\n\n[a.b]\nc = 1\n");
    with alloc = heap() {
        let mut out = cap::String::new();
        let floats = Value::from_in(&[1.0f64, -0.0, 1e300, f64::NAN, f64::NEG_INFINITY], heap());
        ok(write_inline(&floats, &mut out));
        assert_eq!(out.as_str(), "[1.0, -0.0, 1e300, nan, -inf]");
        out.free();
    }
}

#[test]
fn the_writer_refuses_by_path() {
    let mut out = String::new_in(heap());
    let b = Value::array(heap()).item(&1).value(Value::Null).build();
    let a = Value::record(heap()).entry("b", b).build();
    let map = Value::record(heap()).entry("a", a).build_map();
    let error = err(write_document(&map, &mut out, DocumentOptions::CARGO));
    assert_eq!((error.path(), error.what), ("a.b[1]", Unwritable::Null));
    assert_eq!(format(heap(), format_args!("{error}")), "a.b[1]: null has no TOML form");
    with alloc = heap() {
        let mut out = cap::String::new();
        let error = err(write_inline(&Value::from_in(&u64::MAX, heap()), &mut out));
        assert_eq!((error.path(), error.what), ("", Unwritable::Integer(u64::MAX)));
        out.free();
    }
    let mut map = Map::new_in(heap());
    map.insert(String::from_str_in("x", heap()), Value::Bytes(blaze_own::Vec::from_array_in([1u8], heap())));
    let mut out = String::new_in(heap());
    assert_eq!(err(write_document(&map, &mut out, DocumentOptions::CARGO)).what, Unwritable::Bytes);
}

/// A value TOML can say, `depth` levels at most.
fn draw_value(tape: &Tape, depth: u32) -> Value<Alloc<'static>> {
    let kinds: u8 = if depth == 0 { 3 } else { 5 };
    match tape.int_in(0u8..=kinds, "kind") {
        0 => Value::Bool(tape.coin("bool")),
        1 => Value::Int(Int::from_i64(tape.int_in(i64::MIN..=i64::MAX, "i64"))),
        2 => Value::Float(tape.f64_finite("float")),
        3 => Value::Text(String::from_str_in(&tape.text_from("a\"\\'\n\u{1}é ", 0..=6, "text"), heap())),
        4 => Value::array_from(tape.vec(0..=3, "list", |t| draw_value(t, depth - 1)), heap()),
        _ => draw_map(tape, depth - 1),
    }
}

fn draw_map(tape: &Tape, depth: u32) -> Value<Alloc<'static>> {
    let mut map = Map::new_in(heap());
    for (key, value) in tape.vec(0..=4, "map", |t| (t.text_from("ab-. \"é", 0..=3, "key"), draw_value(t, depth))) {
        map.insert(String::from_str_in(&key, heap()), value);
    }
    Value::Map(map)
}

fn harness<B: fmt::Display>(error: B) -> Broken<TripBroken> {
    Broken::Harness(format(heap(), format_args!("{error}")).as_str().into())
}

/// The round trip's and the edits' invariants: each names the texts, as owned strings.
#[derive(Clone, PartialEq, Eq, Debug)]
enum TripBroken {
    /// The text a value was written as did not read back.
    Unread { value: TestString, text: TestString, error: TestString },
    /// The text read back as another value.
    Differs { value: TestString, text: TestString, back: TestString },
    /// Removing a root key gave text that reads as another map than the one without it.
    RemoveDiffers { gone: TestString, text: TestString, out: TestString, got: TestString },
    /// Removing a root key gave text that does not read.
    RemoveUnread { gone: TestString, text: TestString, out: TestString, error: TestString },
    /// Setting a new root key changed bytes other than its own.
    SetOtherBytes { key: TestString, text: TestString, out: TestString },
    /// Setting a new root key gave text that reads as another map than the one with it.
    SetDiffers { key: TestString, out: TestString, got: TestString },
    /// Setting a new root key gave text that does not read.
    SetUnread { key: TestString, out: TestString, error: TestString },
}

impl fmt::Display for TripBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TripBroken::Unread { value, text, error } => write!(f, "{value} wrote {text:?}, which reads as {error}"),
            TripBroken::Differs { value, text, back } => {
                write!(f, "the round trip of {value} through {text:?} gave {back}")
            }
            TripBroken::RemoveDiffers { gone, text, out, got } => {
                write!(f, "removing {gone:?} from {text:?} gave {out:?}, read as {got}")
            }
            TripBroken::RemoveUnread { gone, text, out, error } => {
                write!(f, "removing {gone:?} from {text:?} gave {out:?}: {error}")
            }
            TripBroken::SetOtherBytes { key, text, out } => {
                write!(f, "setting {key:?} in {text:?} changed other bytes: {out:?}")
            }
            TripBroken::SetDiffers { key, out, got } => write!(f, "setting {key:?} gave {out:?}, read as {got}"),
            TripBroken::SetUnread { key, out, error } => write!(f, "setting {key:?} gave {out:?}: {error}"),
        }
    }
}

blaze_sim::plants! {
    /// The bugs the round trip's control plants.
    enum TripPlant breaks TripBroken {
        /// The reader as it is.
        None,
        /// A section's body end one byte short: a key set at the end of the root lands inside
        /// its last line (the old control's "setting" findings, now by variant).
        BodyEndShort => TripBroken::SetUnread { .. } | TripBroken::SetDiffers { .. } | TripBroken::SetOtherBytes { .. },
    }
}

impl TripPlant {
    fn planted(self) -> TomlPlant {
        match self {
            TripPlant::None => TomlPlant::None,
            TripPlant::BodyEndShort => TomlPlant::BodyEndShort,
        }
    }
}

/// read(write(v)) == v for documents; and setting a new key at the root inserts only its own
/// bytes and reads back as the value with that key. Every read is planted with `plant`.
fn round_trip(tape: &Tape, plant: impl Planted<TomlPlant>) -> Result<(), Broken<TripBroken>> {
    let v = draw_map(tape, 3);
    let Value::Map(map) = &v else { unreachable!("draw_map draws a map") };
    let inline_from_depth = tape.int_in(1usize..=4, "inline_from_depth");
    let mut text = String::new_in(heap());
    write_document(map, &mut text, DocumentOptions { inline_from_depth }).map_err(harness)?;
    let text = text.as_str();
    Document::with_parsed_planted(text, Limits::CARGO, heap(), plant, |doc| {
        let back = doc.to_value_in(heap());
        if back != v {
            return Err(Broken::Oracle(TripBroken::Differs {
                value: format(heap(), format_args!("{v:?}")),
                text: String::from_str_in(text, heap()),
                back: format(heap(), format_args!("{back:?}")),
            }));
        }
        // Removing a root key takes its bytes alone and reads back as the map without it.
        if !map.is_empty() {
            let (gone, _) = some(map.entry_at(tape.int_in(0usize..=map.len() - 1, "removed")));
            let mut edit = Edit::new_in(doc, heap());
            edit.remove(some(doc.root().get(gone))).map_err(harness)?;
            let out = edit.finish().map_err(harness)?;
            let out = out.as_str();
            let mut expected = map.clone();
            expected.remove(gone);
            match Document::with_parsed_planted(out, Limits::CARGO, heap(), plant, |doc| doc.to_value_in(heap())) {
                Ok(got) if got == Value::Map(expected) => {}
                Ok(got) => {
                    return Err(Broken::Oracle(TripBroken::RemoveDiffers {
                        gone: String::from_str_in(gone, heap()),
                        text: String::from_str_in(text, heap()),
                        out: String::from_str_in(out, heap()),
                        got: format(heap(), format_args!("{got:?}")),
                    }));
                }
                Err(e) => {
                    return Err(Broken::Oracle(TripBroken::RemoveUnread {
                        gone: String::from_str_in(gone, heap()),
                        text: String::from_str_in(text, heap()),
                        out: String::from_str_in(out, heap()),
                        error: format(heap(), format_args!("{}", e.display(out))),
                    }));
                }
            }
        }
        let key = format(heap(), format_args!("new{}", tape.text_from("xy", 0..=2, "new key")));
        if map.contains_key(&key) {
            return Ok(());
        }
        let new = draw_value(tape, 1);
        let mut edit = Edit::new_in(doc, heap());
        edit.set(doc.root(), &key, &new).map_err(harness)?;
        let out = edit.finish().map_err(harness)?;
        let out = out.as_str();
        let prefix = text.bytes().zip(out.bytes()).take_while(|(a, b)| a == b).count();
        let suffix = text.bytes().rev().zip(out.bytes().rev()).take_while(|(a, b)| a == b).count();
        if prefix + suffix < text.len() {
            return Err(Broken::Oracle(TripBroken::SetOtherBytes {
                key: key.clone(),
                text: String::from_str_in(text, heap()),
                out: String::from_str_in(out, heap()),
            }));
        }
        let mut expected = map.clone();
        expected.insert(String::from_str_in(&key, heap()), new);
        match Document::with_parsed_planted(out, Limits::CARGO, heap(), plant, |doc| doc.to_value_in(heap())) {
            Ok(got) if got == Value::Map(expected) => Ok(()),
            Ok(got) => Err(Broken::Oracle(TripBroken::SetDiffers {
                key,
                out: String::from_str_in(out, heap()),
                got: format(heap(), format_args!("{got:?}")),
            })),
            Err(e) => Err(Broken::Oracle(TripBroken::SetUnread {
                key,
                out: String::from_str_in(out, heap()),
                error: format(heap(), format_args!("{}", e.display(out))),
            })),
        }
    })
    .map_err(|e| {
        Broken::Oracle(TripBroken::Unread {
            value: format(heap(), format_args!("{v:?}")),
            text: String::from_str_in(text, heap()),
            error: format(heap(), format_args!("{}", e.display(text))),
        })
    })?
}

#[test]
fn the_round_trip_and_the_edit_hold() {
    blaze_sim::check(Config::cases(400), |tape| round_trip(tape, NoPlant));
}

#[test]
fn every_round_trip_plant_is_caught_by_its_invariant() {
    blaze_sim::controls(Config::cases(400), |tape, plant: TripPlant| round_trip(tape, plant.planted()));
}

// ---- the caps, drawn (D165) ----

impl blaze_sim::Limits for Limits {
    const SHIPPED: Limits = Limits::SHIPPED;

    fn draw(tape: &Tape) -> Limits {
        let shipped = Limits::SHIPPED;
        Limits {
            most_bytes: tape.limit(shipped.most_bytes, 0, "most bytes of text"),
            most_depth: tape.limit(shipped.most_depth, 0, "most arrays and inline tables open"),
            most_nodes: tape.limit(shipped.most_nodes, 1, "most nodes"),
            most_key_parts: tape.limit(shipped.most_key_parts, 1, "most parts of a dotted key"),
            most_float_len: tape.limit(shipped.most_float_len, 1, "most characters of a float"),
        }
    }
}

blaze_sim::points! {
    /// Where the caps' simulation has to get: each cap refusing, and a text read whole under a
    /// lowered cap.
    enum CapPoint {
        /// `most_bytes` refused the text.
        Bytes,
        /// `most_depth` refused an array or an inline table.
        Depth,
        /// `most_nodes` refused a node.
        Nodes,
        /// `most_key_parts` refused a dotted key.
        KeyParts,
        /// `most_float_len` refused a float.
        FloatLen,
        /// The text read whole under a lowered cap, as it reads under the shipped ones.
        ReadBack,
    }
}

/// What a drawn text holds, measured against each cap.
#[derive(Clone, Copy, Debug)]
struct Measures {
    bytes: usize,
    depth: usize,
    nodes: usize,
    key_parts: usize,
    float_len: usize,
}

/// A text of key/value lines: dotted keys of drawn parts, each value arrays and inline tables
/// nested around a scalar (an integer, a string or a float of drawn digits), with what it
/// holds measured as it is written; the nodes are the shipped read's count.
fn draw_text(tape: &Tape) -> (TestString, Measures) {
    let mut text = String::new_in(heap());
    let mut m = Measures { bytes: 0, depth: 0, nodes: 0, key_parts: 0, float_len: 0 };
    let lines = tape.int_in(1usize..=4, "lines");
    for line in 0..lines {
        let parts = tape.int_in(1usize..=3, "key parts");
        m.key_parts = m.key_parts.max(parts);
        format_into(&mut text, format_args!("k{line}"));
        for part in 1..parts {
            format_into(&mut text, format_args!(".p{part}"));
        }
        text.push_str(" = ");
        let depth = tape.int_in(0usize..=3, "depth");
        m.depth = m.depth.max(depth);
        with alloc = heap() {
            let mut opens = cap::Vec::with_capacity(depth);
            opens.extend_from_iter((0..depth).map(|_| tape.coin("array")));
            for &array in opens.as_slice() {
                text.push_str(if array { "[" } else { "{ x = " });
            }
            match tape.below(3, "scalar") {
                0 => text.push('1'),
                1 => text.push_str("\"s\""),
                _ => {
                    let float = format(
                        heap(),
                        format_args!(
                            "{}.{}e{}",
                            tape.text_from("123456789", 1..=3, "whole"),
                            tape.text_from("0123456789", 1..=3, "fraction"),
                            tape.text_from("0123456789", 1..=2, "exponent"),
                        ),
                    );
                    m.float_len = m.float_len.max(float.len());
                    text.push_str(&float);
                }
            }
            for &array in opens.as_slice().iter().rev() {
                text.push_str(if array { "]" } else { " }" });
            }
            opens.free();
        }
        text.push('\n');
    }
    m.bytes = text.len();
    (text, m)
}

/// The caps' invariants.
#[derive(Clone, PartialEq, Eq, Debug)]
enum CapBroken {
    /// The text did not read under the shipped caps.
    ShippedRefused { text: TestString, error: Error },
    /// A refusal no cap warrants: a cap's refusal of what does not pass it, or another error.
    Unwarranted { text: TestString, error: Error },
    /// Read whole, but as another value than under the shipped caps.
    Differs { text: TestString },
    /// Read whole though the measure `cap` passed its cap.
    Unenforced { text: TestString, cap: &'static str, value: usize, most: usize },
}

impl fmt::Display for CapBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CapBroken::ShippedRefused { text, error } => {
                write!(f, "{text:?} did not read under the shipped caps: {}", error.display(text))
            }
            CapBroken::Unwarranted { text, error } => {
                write!(f, "a refusal of {text:?} no cap warrants: {}", error.display(text))
            }
            CapBroken::Differs { text } => write!(f, "{text:?} read under lowered caps as another value"),
            CapBroken::Unenforced { text, cap, value, most } => {
                write!(f, "{text:?} read whole though its {cap} is {value}, past the cap of {most}")
            }
        }
    }
}

/// The point a refusal reaches when the cap it names was passed by `m`.
fn warranted(m: Measures, what: What) -> Option<CapPoint> {
    match what {
        What::TooLarge { len, most } if len == m.bytes && len > most => Some(CapPoint::Bytes),
        What::TooDeep { most } if m.depth > most => Some(CapPoint::Depth),
        What::TooManyNodes { most } if m.nodes > most => Some(CapPoint::Nodes),
        What::KeyTooLong { most } if m.key_parts > most => Some(CapPoint::KeyParts),
        What::NumberTooLong { most } if m.float_len > most => Some(CapPoint::FloatLen),
        What::TooLarge { .. } | What::TooDeep { .. } | What::TooManyNodes { .. }
        | What::KeyTooLong { .. } | What::NumberTooLong { .. } | What::End { .. }
        | What::Unexpected { .. } | What::Control { .. } | What::BareCarriageReturn
        | What::BadEscape { .. } | What::NotAScalar { .. } | What::LeadingZero
        | What::Underscore | What::IntegerOutOfRange | What::FloatOutOfRange
        | What::NoSuchDatetime | What::Duplicate { .. } | What::Redefined { .. }
        | What::NotATable { .. } | What::Closed { .. } | What::NotAnArrayOfTables { .. }
        | What::Memory(_) => None,
    }
}

/// The first measure of `m` past its cap in `limits`, if any.
fn passed(m: Measures, limits: Limits) -> Option<(&'static str, usize, usize)> {
    [
        ("text length", m.bytes, limits.most_bytes),
        ("depth", m.depth, limits.most_depth),
        ("node count", m.nodes, limits.most_nodes),
        ("key parts", m.key_parts, limits.most_key_parts),
        ("float length", m.float_len, limits.most_float_len),
    ]
    .into_iter()
    .find(|&(_, value, most)| value > most)
}

/// One case: a text, one cap of the five drawn down (the rest shipped, so a case is at one
/// cap's boundary), and the text read: a refusal must be warranted by the cap it names, a read
/// must be whole, within every cap, and the value the shipped caps read.
fn within_caps(tape: &Tape) -> Result<(), Broken<CapBroken>> {
    let (text, mut m) = draw_text(tape);
    let (nodes, want) = match Document::with_parsed(&text, Limits::SHIPPED, heap(), |shipped| {
        (shipped.nodes.len(), shipped.to_value_in(heap()))
    }) {
        Ok(pair) => pair,
        Err(error) => return Err(Broken::Oracle(CapBroken::ShippedRefused { text: text.clone(), error })),
    };
    m.nodes = nodes;
    let drawn: Limits = tape.limits();
    let mut limits = Limits::SHIPPED;
    match tape.below(5, "lowered cap") {
        0 => limits.most_bytes = drawn.most_bytes,
        1 => limits.most_depth = drawn.most_depth,
        2 => limits.most_nodes = drawn.most_nodes,
        3 => limits.most_key_parts = drawn.most_key_parts,
        _ => limits.most_float_len = drawn.most_float_len,
    }
    match Document::with_parsed(&text, limits, heap(), |doc| doc.to_value_in(heap())) {
        Err(error) => match warranted(m, error.what) {
            Some(point) => {
                tape.reach(point);
                Ok(())
            }
            None => Err(Broken::Oracle(CapBroken::Unwarranted { text: text.clone(), error })),
        },
        Ok(got) => {
            if let Some((cap, value, most)) = passed(m, limits) {
                return Err(Broken::Oracle(CapBroken::Unenforced { text: text.clone(), cap, value, most }));
            }
            if got != want {
                return Err(Broken::Oracle(CapBroken::Differs { text: text.clone() }));
            }
            if limits != Limits::SHIPPED {
                tape.reach(CapPoint::ReadBack);
            }
            Ok(())
        }
    }
}

#[test]
fn every_cap_refuses_exactly_what_passes_it() {
    blaze_sim::check(Config::cases(512).must_reach_points(<CapPoint as Point>::IDS), within_caps);
}

/// The text the errors and datetimes said through `write!` before they were `Show`: the
/// oracle the conversion is held to, byte for byte.
fn said_before(what: What) -> TestString {
    match what {
        What::TooLarge { len, most } => format(heap(), format_args!("the text is {len} bytes, past the limit of {most}")),
        What::TooDeep { most } => format(heap(), format_args!("more than {most} arrays and inline tables are open")),
        What::Unexpected { found, expected } => format(heap(), format_args!("{found:?} where {} was wanted", expected_text(expected))),
        What::Control { ch } => format(heap(), format_args!("control character {ch:?} is not allowed here")),
        What::BadEscape { found } => format(heap(), format_args!("`\\{found}` is no escape")),
        What::NotAScalar { value } => format(heap(), format_args!("U+{value:04X} is not a Unicode scalar value")),
        What::Closed { first } => format(heap(), format_args!("the inline table or array at byte {first} is closed once written")),
        What::TooManyNodes { .. } | What::KeyTooLong { .. } | What::End { .. }
        | What::BareCarriageReturn | What::LeadingZero | What::Underscore | What::NumberTooLong { .. }
        | What::IntegerOutOfRange | What::FloatOutOfRange | What::NoSuchDatetime | What::Duplicate { .. }
        | What::Redefined { .. } | What::NotATable { .. } | What::NotAnArrayOfTables { .. }
        | What::Memory(_) => panic!("no oracle for {what:?}"),
    }
}

fn expected_text(expected: Expected) -> &'static str {
    match expected {
        Expected::Key => "a key",
        Expected::Quote => "the closing quote",
        Expected::CommaOrEndArray => "`,` or `]`",
        Expected::Equals | Expected::Value | Expected::EndOfLine | Expected::CloseHeader
        | Expected::CloseArrayHeader | Expected::CommaOrEndInline | Expected::Digit
        | Expected::Hex | Expected::DatetimePart => panic!("no oracle for {expected:?}"),
    }
}

/// The `Show` conversion's invariant.
#[derive(Clone, PartialEq, Eq, Debug)]
enum ShowBroken {
    /// The `Show` form says `got` where `write!` said `want`.
    Differs { got: TestString, want: TestString },
}

impl fmt::Display for ShowBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ShowBroken::Differs { got, want } => write!(f, "the Show form says {got:?}; write! said {want:?}"),
        }
    }
}

fn shows_as_before(tape: &Tape) -> Result<(), Broken<ShowBroken>> {
    let chars = ['a', '\'', '"', '\n', '\u{1}', '\u{7f}', 'é'];
    let pick = |tape: &Tape| *tape.one_of(&chars, "char");
    let expected = *tape.one_of(&[Expected::Key, Expected::Quote, Expected::CommaOrEndArray], "expected");
    let n = usize::try_from(tape.next_u64("n")).unwrap_or(0);
    let what = match tape.below(7, "what") {
        0 => What::TooLarge { len: n, most: n / 3 },
        1 => What::TooDeep { most: n },
        2 => What::Unexpected { found: pick(tape), expected },
        3 => What::Control { ch: pick(tape) },
        4 => What::BadEscape { found: pick(tape) },
        5 => What::NotAScalar { value: tape.next_u32("scalar") >> tape.below(32, "shift") },
        _ => What::Closed { first: n },
    };
    let error = Error { at: n, what };
    let datetime = Datetime {
        date: tape.coin("date").then(|| crate::doc::Date { year: 1979, month: 5, day: 7 }),
        time: tape.coin("time").then(|| crate::doc::Time { hour: 7, minute: 3, second: 0, nanosecond: tape.next_u32("ns") % 1_000_000_000 }),
        offset: match tape.below(3, "offset") {
            0 => None,
            1 => Some(crate::doc::Offset::Z),
            _ => Some(crate::doc::Offset::Minutes(i16::try_from(tape.below(1440, "minutes")).unwrap_or(0) - 720)),
        },
    };
    let datetime_before = {
        let mut s = String::new_in(heap());
        if let Some(d) = datetime.date {
            format_into(&mut s, format_args!("{:04}-{:02}-{:02}", d.year, d.month, d.day));
            if datetime.time.is_some() {
                s.push('T');
            }
        }
        if let Some(t) = datetime.time {
            format_into(&mut s, format_args!("{:02}:{:02}:{:02}", t.hour, t.minute, t.second));
            if t.nanosecond > 0 {
                let fraction = format(heap(), format_args!("{:09}", t.nanosecond));
                s.push('.');
                s.push_str(fraction.trim_end_matches('0'));
            }
        }
        match datetime.offset {
            None => {}
            Some(crate::doc::Offset::Z) => s.push('Z'),
            Some(crate::doc::Offset::Minutes(m)) => {
                let sign = if m < 0 { '-' } else { '+' };
                let m = m.unsigned_abs();
                format_into(&mut s, format_args!("{sign}{:02}:{:02}", m / 60, m % 60));
            }
        }
        s
    };
    for (got, want) in [
        (format(heap(), format_args!("{what}")), said_before(what)),
        (format(heap(), format_args!("{error}")), format(heap(), format_args!("{} at byte {n}", said_before(what)))),
        (format(heap(), format_args!("{datetime}")), datetime_before),
    ] {
        if got != want {
            return Err(Broken::Oracle(ShowBroken::Differs { got, want }));
        }
    }
    Ok(())
}

#[test]
fn errors_and_datetimes_show_as_write_said() {
    blaze_sim::check(Config::cases(500), shows_as_before);
}

/// Every allocation and growth a manifest's parse makes (its node columns, its string arena,
/// its datetimes), refused one at a time, comes back as the parse's own `What::Memory` error
/// with nothing left live: never a panic. tempo's `blaze check` (2026-11-17) died in this parse
/// when the allocator it was handed was full; the caller's job must fail, by the manifest's
/// name, and the process go on (rule 20). Prints nothing when it passes; a wrong parse prints
/// the run that broke it, e.g. "with allocation or growth #3 refused the run still succeeded:
/// the refusal was swallowed", or the panic "a refused allocation read as another error: ...".
#[test]
fn every_refused_allocation_is_the_documents_memory_error() {
    let text = "[package]\nname = \"big\"\nversion = \"0.1.0\"\nauthors = [\"a\\tb\", 'c', '''d''']\nwhen = 1979-05-27T07:32:00Z\n\n[dependencies]\nserde = { version = \"1\", features = [\"derive\"] }\n\n[[bin]]\nname = \"x\\u00e9\"\n";
    let events = blaze_own::testing::every_failure(&heap(), |alloc| match Document::with_parsed(text, Limits::CARGO, alloc, |doc| doc.nodes.len()) {
        Ok(len) => Ok(len),
        Err(Error { what: What::Memory(_), .. }) => Err("the document's memory error"),
        Err(other) => panic!("a refused allocation read as another error: {}", other.display(text)),
    });
    match events {
        Ok(events) => assert!(events >= 3, "the parse asked for {events} allocations: its columns, arena and datetimes are three at least"),
        Err(broke) => panic!("{broke}"),
    }
}

/// Every allocation and growth while parsing TOML 1.1 forms (multiline inline tables with
/// comments and trailing commas, `\e`/`\xHH` escapes, times without seconds), refused one at a
/// time, returns `What::Memory` and frees every prior allocation with zero leaks.
#[test]
fn toml_1_1_every_refused_allocation_leaks_nothing() {
    let text = "[package.metadata]\nexample = {\n    # comment\n    enabled = true,\n    esc = \"a\\eb\\x41\\xe9\",\n    when = 1979-05-27T07:32Z,\n    nested = { # inner\n        t = 07:32,\n    },\n}\n";
    let events = blaze_own::testing::every_failure(&heap(), |alloc| match Document::with_parsed(text, Limits::CARGO, alloc, |doc| doc.nodes.len()) {
        Ok(len) => Ok(len),
        Err(Error { what: What::Memory(_), .. }) => Err("the document's memory error"),
        Err(other) => panic!("a refused allocation read as another error: {}", other.display(text)),
    });
    match events {
        Ok(events) => assert!(events >= 3, "expected at least 3 allocations (columns, arena, datetimes), saw {events}"),
        Err(broke) => panic!("{broke}"),
    }
}

#[test]
fn root_counts_against_node_limit() {
    let limits = Limits { most_nodes: 0, ..Limits::CARGO };
    assert_eq!(refused_in("", limits), Error { at: 0, what: What::TooManyNodes { most: 0 } });
}

#[test]
fn dotted_definition_claims_an_implicit_table_once() {
    with_doc("[a.b.c]\n[a]\nb.d=1\nb.e=2", |doc| {
        let b = some(some(doc.root().get("a")).get("b"));
        assert_eq!(b.origin(), Origin::Dotted);
        assert_eq!(some(b.get("d")).as_integer(), Some(1));
    });
    assert_eq!(refused("[a.b.c]\n[a]\nb.d=1\n[a.b]").what, What::Redefined { first: 3 });
    assert_eq!(refused("[a.b.c]\n[a]\nb.c.d=1").what, What::Redefined { first: 5 });
}

#[test]
fn indexed_keys_compare_decoded_text_within_each_parent() {
    let mut text = String::from_str_in("'é'=0\n", heap());
    for i in (0..1024).rev() {
        format_into(&mut text, format_args!("k{i}=1\n"));
    }
    let at = text.len();
    text.push_str("\"\\u00e9\"=2");
    assert_eq!(refused(&text), Error { at, what: What::Duplicate { first: 0 } });
    text.truncate(at);
    text.push_str("[[a]]\n'é'=2\n[[a]]\n'é'=3\n");
    with_doc(&text, |doc| {
        assert_eq!(some(doc.root().children().next()).as_integer(), Some(0));
        assert_eq!(doc.root().len(), 1026);
        let array = some(doc.root().get("a"));
        assert_eq!(array.len(), 2);
        assert_eq!(some(some(array.at(1)).get("é")).as_integer(), Some(3));
        assert!(array.at(usize::MAX).is_none());
    });
}

#[test]
fn numeric_boundaries_and_signed_nan_bits() {
    with_doc("x=+nan\ny=-nan\nz=-9223372036854775808", |doc| {
        assert_eq!(some(some(doc.root().get("x")).as_float()).to_bits(), 0x7ff8_0000_0000_0000);
        assert_eq!(some(some(doc.root().get("y")).as_float()).to_bits(), 0xfff8_0000_0000_0000);
        assert_eq!(some(doc.root().get("z")).as_integer(), Some(i64::MIN));
    });
    assert_eq!(refused("x=-9223372036854775809").what, What::IntegerOutOfRange);
    assert_eq!(refused("x=1e+é").what, What::Unexpected { found: 'é', expected: Expected::Digit });
}
