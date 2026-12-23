//! RFC 8259's strictness case by case with offsets, deep nesting against the bound, big
//! numbers, escapes and surrogate pairs, invalid UTF-8; the writers' exact text; the round
//! trips with their planted-bug controls; and the reader's caps, each drawn and reached.

use core::alloc::Allocator;
use core::fmt;
use core::iter::repeat_n;

use blaze_data::{Cursor, FromValue, Int, Map, ShapeError, ToValue, Value};
use blaze_own::{Alloc, DropWith, String, Vec, cap};
use blaze_sim::{Broken, Config, NoPlant, Planted, Point, Tape, check, controls};

use crate::{
    BytesAs, Duplicates, Error, Event, Expected, JsonPlant, KeyOrder, Limits, Reader, StreamError, StreamWhat, Style,
    Unwritable, What, WriteOptions, Writer, line_col, read_in, to_string_in, to_string_planted,
};

type TestString = String<Alloc<'static>>;

/// The test's allocator (D102): the process heap's handle, never `Global`.
fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

/// A value in the test's allocator.
type V = Value<Alloc<'static>>;

/// A plain struct for the typed shortcuts.
struct Run<'a> {
    suite: String<Alloc<'a>>,
    timeout: u32,
    ids: Option<cap::Vec<u64>>,
}

impl Drop for Run<'_> {
    fn drop(&mut self) {
        if let Some(ids) = self.ids.take() {
            ids.drop_with(*self.suite.allocator());
        }
    }
}

impl<'a> FromValue<Alloc<'a>> for Run<'a> {
    fn from_value(c: &Cursor<'_, '_, Alloc<'a>>) -> Result<Self, ShapeError<Alloc<'a>>> {
        c.fields(|f| {
            let suite = f.take("suite")?;
            let timeout = f.take("timeout")?;
            let ids = match f.cursor_opt("ids")? {
                Some(field) if !field.is_null() => with alloc = *c.alloc() {
                    let mut ids = cap::Vec::new();
                    for index in 0..field.list()?.len() {
                        ids.push(field.index(index)?.get::<u64>()?);
                    }
                    Some(ids)
                },
                Some(_) | None => None,
            };
            Ok(Self { suite, timeout, ids })
        })
    }
}

impl<A: Allocator + Clone> ToValue<A> for Run<'_> {
    fn to_value(&self, alloc: A) -> Value<A> {
        Value::record(alloc)
            .field("suite", &self.suite)
            .field("timeout", &self.timeout)
            .opt_field("ids", &self.ids)
            .build()
    }
}

#[track_caller]
fn ok<T, E: fmt::Debug>(result: Result<T, E>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("unexpected error: {error:?}"),
    }
}

#[track_caller]
fn err<T: fmt::Debug, E>(result: Result<T, E>) -> E {
    match result {
        Err(error) => error,
        Ok(value) => panic!("unexpected success: {value:?}"),
    }
}

#[track_caller]
fn some<T>(value: Option<T>) -> T {
    let Some(value) = value else { panic!("expected a value") };
    value
}

/// Compare the capability writers with the explicit allocator entry point.
#[test]
fn typed_shortcuts_read_strictly_and_write() {
    use crate::{FromJsonError, from_slice_in, to_string_of_in};

    let read = |bytes: &[u8]| from_slice_in::<Run<'static>, Alloc<'static>>(bytes, Limits::SHIPPED, heap());
    let run = ok(read(br#"{"suite": "unit", "timeout": 30}"#));
    let a = heap();
    with alloc = a {
        let compact = ok(crate::to_string(&run));
        let pretty = ok(crate::to_string_pretty(&run));
        assert_eq!(compact.as_str(), ok(to_string_of_in(&run, WriteOptions::COMPACT, a)).as_str());
        assert_eq!(pretty.as_str(), ok(to_string_of_in(&run, WriteOptions::PRETTY, a)).as_str());
    };
    let populated = ok(read(br#"{"suite":"unit","timeout":30,"ids":[1,2]}"#));
    assert_eq!(populated.ids.as_ref().map(|ids| ids.as_slice()), Some([1, 2].as_slice()));
    assert!(matches!(read(br#"{"suite":"unit","timeout":30,"ids":[1,false]}"#), Err(FromJsonError::Shape(_))));
    assert_eq!((run.suite.as_str(), run.timeout, run.ids.is_none()), ("unit", 30, true));
    assert_eq!(ok(to_string_of_in(&run, WriteOptions::COMPACT, heap())).as_str(), r#"{"suite":"unit","timeout":30}"#);
    assert_eq!(
        ok(to_string_of_in(&run, WriteOptions::PRETTY, heap())).as_str(),
        "{\n  \"suite\": \"unit\",\n  \"timeout\": 30\n}"
    );

    let unknown = read(br#"{"suite": "u", "timeout": 1, "timout": 2}"#);
    let Err(FromJsonError::Shape(error)) = unknown else { panic!("an unknown field is refused") };
    assert!(blaze_own::text::format(heap(), core::format_args!("{error}")).contains("unknown field \"timout\""), "{error}");
    let syntax = read(b"{\"suite\": ");
    assert!(matches!(syntax, Err(FromJsonError::Syntax(Error { at: 10, .. }))));
    let kind = read(br#"{"suite": "u", "timeout": "30"}"#);
    let Err(FromJsonError::Shape(error)) = kind else { panic!("text is no integer") };
    assert_eq!(blaze_own::text::format(heap(), core::format_args!("{error}")), "timeout: expected integer, found text");
}

fn read(text: &str) -> V {
    match read_in(text.as_bytes(), Limits::SHIPPED, heap()) {
        Ok(value) => value,
        Err(error) => panic!("{text:?}: {error}"),
    }
}

fn refused(text: &[u8]) -> Error {
    match read_in(text, Limits::SHIPPED, heap()) {
        Ok(value) => panic!("{text:?} read as {value:?}"),
        Err(error) => error,
    }
}

fn compact(value: &V) -> TestString {
    ok(to_string_in(value, WriteOptions::COMPACT, heap()))
}

#[test]
fn values_read_as_written() {
    let v = read(r#" {"a": [1, -2, 2.5, "x", true, false, null], "b": {}, "c": []} "#);
    let items = V::array(heap())
        .item(&1u64)
        .item(&-2i64)
        .item(&2.5f64)
        .item("x")
        .item(&true)
        .item(&false)
        .value(V::Null)
        .build();
    let expected = V::record(heap())
        .entry("a", items)
        .entry("b", V::empty_object(heap()))
        .entry("c", V::empty_array(heap()))
        .build();
    assert_eq!(v, expected);
    assert!(some(v.as_map()).iter().map(|(k, _)| k).eq(["a", "b", "c"]), "the text order");
    assert_eq!(read("0"), V::Int(Int::from_u64(0)));
    assert_eq!(read("-0.0").as_f64().map(f64::to_bits), Some((-0.0f64).to_bits()));
    assert_eq!(read("1E+2").as_f64(), Some(100.0));
    assert_eq!(read("1e-400").as_f64(), Some(0.0), "underflow is zero, as IEEE has it");
}

#[test]
fn big_numbers_are_exact_or_refused() {
    assert_eq!(read("18446744073709551615").as_u64(), Some(u64::MAX));
    assert_eq!(read("-9223372036854775808").as_i64(), Some(i64::MIN));
    assert_eq!(compact(&V::Int(Int::from_i64(i64::MIN))), "-9223372036854775808");
    let minimum = blaze_own::text::format(heap(), core::format_args!("{}", i128::MIN));
    assert_eq!(refused(minimum.as_bytes()).what, What::IntegerOutOfRange);
    assert_eq!(refused(b"18446744073709551616"), Error { at: 0, what: What::IntegerOutOfRange });
    assert_eq!(refused(b"[-9223372036854775809]"), Error { at: 1, what: What::IntegerOutOfRange });
    assert_eq!(refused(b"1e400"), Error { at: 0, what: What::FloatOutOfRange });
    assert_eq!(read("9007199254740993").as_u64(), Some(9007199254740993), "never through a float");
    let mut long = String::from_str_in("1", heap());
    long.extend(repeat_n('0', 100));
    assert_eq!(refused(long.as_bytes()).what, What::NumberTooLong { most: 100 });
}

#[test]
fn extreme_exponents_and_long_fractions_respect_the_token_budget() {
    assert_eq!(refused(b"[1e99999999999999999999]"), Error { at: 1, what: What::FloatOutOfRange });
    assert_eq!(read("-1e-99999999999999999999").as_f64().map(f64::to_bits), Some((-0.0f64).to_bits()));
    let mut text = String::from_str_in("[0.", heap());
    text.extend(repeat_n('9', 8192));
    text.push(']');
    assert_eq!(refused(text.as_bytes()), Error { at: 1, what: What::NumberTooLong { most: 100 } });
}

#[test]
fn number_limits_stop_each_run_and_errors_are_terminal() {
    let limits = Limits { most_number_len: 4, ..Limits::SHIPPED };
    for text in ["12345.", "1.234e", "1e+23"] {
        assert_eq!(err(read_in(text.as_bytes(), limits, heap())).what, What::NumberTooLong { most: 4 });
    }
    assert!(read_in(b"1e+2", limits, heap()).is_ok());
    for text in ["1e400 null", "18446744073709551616 true", r#"{"bad" "ok":1}"#, "tru true"] {
        let mut reader = ok(Reader::new_in(text.as_bytes(), Limits::SHIPPED, heap()));
        if text.starts_with('{') {
            assert!(matches!(reader.next(), Ok(Some(crate::Item { event: Event::StartMap, .. }))));
        }
        let first = err(reader.next());
        assert_eq!(reader.next(), Err(first));
    }
}

#[test]
fn escapes_and_surrogate_pairs() {
    assert_eq!(read(r#""\"\\\/\b\f\n\r\té\u0000""#), V::text("\"\\/\u{8}\u{c}\n\r\té\u{0}", heap()));
    assert_eq!(read(r#""\uD83D\uDE00""#), V::text("\u{1F600}", heap()));
    assert_eq!(read(r#""\uDBFF\uDFFF""#), V::text("\u{10FFFF}", heap()));
    assert_eq!(refused(br#""\uDBFF\uD800""#), Error { at: 1, what: What::LoneSurrogate });
    assert_eq!(refused(r#""\uD83D\ué000""#.as_bytes()).what, What::LoneSurrogate);
    assert_eq!(refused(r#"{"😀":1,"\uD83D\uDE00":2}"#.as_bytes()).what, What::DuplicateKey);
    assert_eq!(read(r#""😀""#), V::text("\u{1F600}", heap()));
    assert_eq!(read("\"é😀\""), V::text("é😀", heap()));
    assert_eq!(refused(br#""\ud800""#), Error { at: 1, what: What::LoneSurrogate });
    assert_eq!(refused(br#""\ud800A""#), Error { at: 1, what: What::LoneSurrogate });
    assert_eq!(refused(br#""\udc00""#), Error { at: 1, what: What::LoneSurrogate });
    assert_eq!(refused(br#""\udc00\ud800""#), Error { at: 1, what: What::LoneSurrogate });
    assert_eq!(refused(br#""\x""#), Error { at: 2, what: What::BadEscape { found: 'x' } });
    for byte in 0u8..=0x1f {
        let raw = [b'"', b'a', byte, b'b', b'"'];
        assert_eq!(refused(&raw), Error { at: 2, what: What::Control { byte } });
    }
    assert_eq!(refused(b"\"abc"), Error { at: 4, what: What::End { expected: Expected::Quote } });
}

#[test]
fn malformed_unicode_escapes_identify_the_first_bad_digit() {
    for (text, at, found) in [(r#""\u12g4""#, 5, 'g'), (r#"{"\u123é":0}"#, 7, 'é'), (r#""\u1""#, 4, '"')] {
        assert_eq!(refused(text.as_bytes()), Error { at, what: What::Unexpected { found, expected: Expected::Hex } });
    }
    assert_eq!(refused(br#""\u123"#), Error { at: 6, what: What::End { expected: Expected::Hex } });
}

#[test]
fn escaped_keys_compare_after_decoding_beyond_the_reservation_cap() {
    let mut text = String::from_str_in("{\"", heap());
    text.extend(repeat_n('a', 4097));
    text.push_str("\":0,");
    let at = text.len();
    text.push('"');
    for _ in 0..4097 {
        text.push_str(r"\u0061");
    }
    text.push_str("\":1}");
    assert_eq!(refused(text.as_bytes()), Error { at, what: What::DuplicateKey });
    let last = Limits { duplicates: Duplicates::LastWins, ..Limits::SHIPPED };
    let value = ok(read_in(text.as_bytes(), last, heap()));
    let map = some(value.as_map());
    assert_eq!(map.len(), 1);
    assert_eq!(map.iter().next().map(|(key, v)| (key.len(), v.as_u64())), Some((4097, Some(1))));
}

#[test]
fn escaped_text_reserves_its_decoded_byte_length() {
    let value = read(r#""é\n\u0061\u20AC\uD83D\uDE00""#);
    let Value::Text(text) = &value else { panic!("expected text") };
    assert_eq!(text.as_str(), "é\na€😀");
    assert_eq!(text.capacity(), text.len());
}

#[test]
fn invalid_utf8_is_refused_where_it_starts() {
    assert_eq!(refused(b"\"ab\xff\""), Error { at: 3, what: What::Utf8 });
    assert_eq!(refused(b"[\"\xc3\"]"), Error { at: 2, what: What::Utf8 }, "a cut sequence");
    assert_eq!(refused(b"\"\xed\xa0\x80\""), Error { at: 1, what: What::Utf8 }, "an encoded surrogate");
    assert_eq!(refused(b"\"\xc0\xaf\""), Error { at: 1, what: What::Utf8 }, "an overlong slash");
}

#[test]
fn what_rfc_8259_leaves_out_is_refused() {
    let at = |text: &str, at: usize, what: What| assert_eq!(refused(text.as_bytes()), Error { at, what }, "{text:?}");
    let unexpected = |found, expected| What::Unexpected { found, expected };
    at("", 0, What::End { expected: Expected::Value });
    at("   ", 3, What::End { expected: Expected::Value });
    at("[1,]", 3, unexpected(']', Expected::Value));
    at("{\"a\":1,}", 7, unexpected('}', Expected::Key));
    at("[1 2]", 3, unexpected('2', Expected::CommaOrEndList));
    at("{\"a\" 1}", 5, unexpected('1', Expected::Colon));
    at("{a:1}", 1, unexpected('a', Expected::KeyOrEndMap));
    at("// c\n1", 0, unexpected('/', Expected::Value));
    at("[1] /* c */", 4, unexpected('/', Expected::End));
    at("'a'", 0, unexpected('\'', Expected::Value));
    at("01", 0, What::LeadingZero);
    at("-01", 1, What::LeadingZero);
    at("+1", 0, unexpected('+', Expected::Value));
    at("1.", 2, What::End { expected: Expected::Digit });
    at(".5", 0, unexpected('.', Expected::Value));
    at("1e", 2, What::End { expected: Expected::Digit });
    at("-0.1E+", 6, What::End { expected: Expected::Digit });
    at("[1e-]", 4, unexpected(']', Expected::Digit));
    at("-", 1, What::End { expected: Expected::Digit });
    at("NaN", 0, unexpected('N', Expected::Value));
    at("Infinity", 0, unexpected('I', Expected::Value));
    at("tru", 3, What::End { expected: Expected::Literal("true") });
    at("nul1", 3, unexpected('1', Expected::Literal("null")));
    at("1 2", 2, unexpected('2', Expected::End));
    at("null\r\n\t \0", 8, unexpected('\0', Expected::End));
    at("{}[]", 2, unexpected('[', Expected::End));
    at("true\u{c}", 4, unexpected('\u{c}', Expected::End));
    at("{\"a\":1,\"a\":2}", 7, What::DuplicateKey);
    at("[1", 2, What::End { expected: Expected::CommaOrEndList });
    at("{\"a\":1", 6, What::End { expected: Expected::CommaOrEndMap });
    let last = Limits { duplicates: Duplicates::LastWins, ..Limits::SHIPPED };
    let v = ok(read_in(b"{\"a\":1,\"b\":0,\"a\":2}", last, heap()));
    assert_eq!(v.get("a").and_then(V::as_u64), Some(2));
    assert_eq!(some(v.as_map()).iter().next().map(|(k, _)| k), Some("a"), "the first place is kept");
}

#[test]
fn nesting_is_bounded() {
    let deep = |n: usize| {
        let mut text = String::new_in(heap());
        text.extend(repeat_n('[', n));
        text.extend(repeat_n(']', n));
        text
    };
    assert!(read_in(deep(128).as_bytes(), Limits::SHIPPED, heap()).is_ok());
    assert_eq!(refused(deep(129).as_bytes()), Error { at: 128, what: What::TooDeep { most: 128 } });
    let small = Limits { most_bytes: 3, ..Limits::SHIPPED };
    assert_eq!(err(read_in(b"[1] ", small, heap())).what, What::TooLarge { len: 4, most: 3 });
}

/// `n` levels, lists and maps by turns, around a `0`.
fn nested_text(n: usize) -> TestString {
    let mut text = String::new_in(heap());
    for i in 0..n {
        text.push_str(if i % 2 == 0 { "[" } else { "{\"k\":" });
    }
    text.push('0');
    for i in (0..n).rev() {
        text.push(if i % 2 == 0 { ']' } else { '}' });
    }
    text
}

#[test]
fn deep_nesting_reads_writes_and_drops_at_one_million_levels() {
    for (n, limits) in [(128, Limits::SHIPPED), (1_000_000, Limits { most_depth: 1_000_000, ..Limits::SHIPPED })] {
        let alloc = heap();
        let text = nested_text(n);
        let value = ok(read_in(text.as_bytes(), limits, alloc));
        let written = ok(to_string_in(&value, WriteOptions::COMPACT, alloc));
        assert_eq!(written.as_str(), text.as_str(), "write(read(text)) is the text");
        // Indentation is quadratic at depth. Reuse the compact output for the deep case.
        let input = if n <= 128 { ok(to_string_in(&value, WriteOptions::PRETTY, alloc)) } else { written };
        drop(value);
        // Compared as text: `==` on values recurses, the one walk here that may.
        let again = ok(read_in(input.as_bytes(), limits, alloc)).copy_in(alloc);
        assert_eq!(ok(to_string_in(&again, WriteOptions::COMPACT, alloc)).as_str(), text.as_str());
        drop(again);
        let mut out = String::new_in(alloc);
        let mut writer = Writer::new_in(&mut out, alloc);
        let mut reader = ok(Reader::new_in(text.as_bytes(), limits, alloc));
        while let Some(item) = ok(reader.next()) {
            ok(writer.event(&item.event));
        }
        ok(writer.finish());
        assert_eq!(out.as_str(), text.as_str(), "the event writer at the same depth");
        let past = nested_text(n + 1);
        // Avoid recursively formatting a million-level value if the depth check regresses.
        let error = err(read_in(past.as_bytes(), limits, alloc).map(drop));
        assert_eq!(error.what, What::TooDeep { most: n });
    }
}

#[test]
fn errors_carry_line_and_column() {
    let text = "{\n  \"é\": [1,\n  ]\n}";
    let error = refused(text.as_bytes());
    assert_eq!(error.line_col(text.as_bytes()), (3, 3));
    assert_eq!(line_col(b"ab\ncd", 4), (2, 2));
    assert_eq!(line_col("é\nx".as_bytes(), 2), (1, 2), "columns count characters");
    assert!(blaze_own::text::format(heap(), core::format_args!("{error}")).contains("byte"), "{error}");
}

#[test]
fn the_writer_is_deterministic() {
    let numbers = V::array(heap()).item(&1u64).item(&2.5f64).item(&1e100f64).item(&0.1f64).build();
    let inner = V::record(heap()).entry("d", numbers).field("c", "q\"\\\n\u{1}é").build();
    let v = V::record(heap()).field("b", &1u64).entry("a", inner).entry("", V::Null).build();
    assert_eq!(compact(&v), r#"{"":null,"a":{"c":"q\"\\\n\u0001é","d":[1,2.5,1e100,0.1]},"b":1}"#);
    let insertion = WriteOptions { keys: KeyOrder::Insertion, ..WriteOptions::COMPACT };
    assert_eq!(
        ok(to_string_in(&v, insertion, heap())).as_str(),
        r#"{"b":1,"a":{"d":[1,2.5,1e100,0.1],"c":"q\"\\\n\u0001é"},"":null}"#
    );
    let nested = V::record(heap())
        .entry("a", V::array(heap()).item(&1u64).value(V::empty_object(heap())).build())
        .entry("b", V::empty_array(heap()))
        .build();
    let pretty = ok(to_string_in(&nested, WriteOptions::PRETTY, heap()));
    assert_eq!(pretty.as_str(), "{\n  \"a\": [\n    1,\n    {}\n  ],\n  \"b\": []\n}");
    let one = WriteOptions { style: Style::Pretty { indent: 1 }, ..WriteOptions::PRETTY };
    assert_eq!(ok(to_string_in(&V::empty_array(heap()), one, heap())).as_str(), "[]");
    assert_eq!(compact(&V::Float(1.0)), "1.0");
    assert_eq!(compact(&V::Float(-0.0)), "-0.0");
}

#[test]
fn pretty_indent_tracks_each_level_past_shipped_depth() {
    let limits = Limits { most_depth: 256, ..Limits::SHIPPED };
    let input = nested_text(256);
    let v = ok(read_in(input.as_bytes(), limits, heap()));
    let text = ok(to_string_in(&v, WriteOptions::PRETTY, heap()));
    for (line, content) in text.as_str().lines().enumerate() {
        let depth = 256 - line.abs_diff(256);
        assert_eq!(content.len() - content.trim_start().len(), 2 * depth);
    }
    assert_eq!(compact(&ok(read_in(text.as_bytes(), limits, heap()))), input);
}

#[test]
fn custom_base64_symbols_cannot_break_json_strings() {
    use blaze_base64::{Alphabet, Engine, Padding};
    const SPECIAL: Alphabet = Alphabet::new(b"\"\\\nDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/");
    const NUL: Alphabet = Alphabet::new(b"\0BCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/");
    // Symbols 0, 1, 2, 0 followed by a full chunk boundary and a padded tail.
    let bytes = [0, 16, 128].into_iter().chain([0; 46]);
    let value = V::Bytes(Vec::from_iter_in(bytes, heap()));
    let options = |alphabet: &'static Alphabet| WriteOptions {
        bytes: BytesAs::Base64(Engine::new(alphabet, Padding::Padded)),
        ..WriteOptions::COMPACT
    };
    let text = ok(to_string_in(&value, options(&SPECIAL), heap()));
    let mut decoded = String::from_str_in("\"\\\n", heap());
    decoded.extend(repeat_n('"', 63));
    decoded.push_str("==");
    assert_eq!(read(text.as_str()), V::Text(decoded));
    let text = ok(to_string_in(&value, options(&NUL), heap()));
    let mut decoded = String::from_str_in("\0BC", heap());
    decoded.extend(repeat_n('\0', 63));
    decoded.push_str("==");
    assert_eq!(read(text.as_str()), V::Text(decoded));
}

#[test]
fn what_json_cannot_say_is_refused_by_path() {
    let bytes = V::Bytes(Vec::from_slice_in(b"hi", heap()));
    let items = V::array(heap()).item(&0u64).value(bytes).build();
    let v = V::record(heap()).entry("a", items).build();
    let error = err(to_string_in(&v, WriteOptions::COMPACT, heap()));
    assert_eq!((error.path(), error.what), ("a[1]", Unwritable::Bytes));
    let a = heap();
    let result = with alloc = a { crate::to_string(&v) };
    match result {
        Err(error) => assert_eq!((error.path(), error.what), ("a[1]", Unwritable::Bytes)),
        Ok(text) => {
            text.drop_with(a);
            panic!("typed writer accepted bytes without an encoding");
        }
    }
    let base64 = WriteOptions { bytes: BytesAs::Base64(blaze_base64::STANDARD), ..WriteOptions::COMPACT };
    assert_eq!(ok(to_string_in(&v, base64, heap())).as_str(), r#"{"a":[0,"aGk="]}"#);
    let nan = V::record(heap()).field("x y", &f64::NAN).build();
    let error = err(to_string_in(&nan, WriteOptions::COMPACT, heap()));
    assert_eq!(blaze_own::text::format(heap(), core::format_args!("{error}")), r#""x y": NaN has no JSON form"#);
    for x in [f64::INFINITY, f64::NEG_INFINITY] {
        let error = err(to_string_in(&V::Float(x), WriteOptions::COMPACT, heap()));
        assert_eq!(error.what, Unwritable::NonFinite(x));
    }
}

#[test]
fn the_reader_streams_events() {
    let text = br#"{"a": [1, "x\n"], "b": "y"}"#;
    let mut reader = ok(Reader::new_in(text, Limits::SHIPPED, heap()));
    with alloc = heap() {
        let mut seen = cap::Vec::new();
        while let Some(item) = ok(reader.next()) {
            let shown = match item.event {
                Event::Key(k) | Event::Text(k) => {
                    let suffix = if k.as_plain().is_some() { "" } else { "*" };
                    blaze_own::text::format(heap(), core::format_args!("{}:{}{suffix}", item.at, k.raw()))
                }
                Event::Null | Event::Bool(_) | Event::Int(_) | Event::Float(_) |
                Event::StartList | Event::EndList | Event::StartMap | Event::EndMap => {
                    blaze_own::text::format(heap(), core::format_args!("{}:{:?}", item.at, item.event))
                }
            };
            seen.push(shown);
        }
        assert_eq!(
            seen.as_slice(),
            ["0:StartMap", "1:a", "6:StartList", "7:Int(Int(NonNegative(1)))", "10:x\\n*", "15:EndList", "18:b", "23:y", "26:EndMap"]
        );
    };
}

#[test]
fn the_event_writer_checks_its_order() {
    let mut out = String::new_in(heap());
    let mut writer = Writer::new_in(&mut out, heap());
    let a = crate::Str::plain("a");
    assert_eq!(err(writer.event(&Event::Key(a))).what, StreamWhat::KeyHere);
    ok(writer.event(&Event::StartMap));
    assert_eq!(err(writer.event(&Event::Null)).what, StreamWhat::ValueWithoutKey);
    ok(writer.event(&Event::Key(a)));
    assert_eq!(err(writer.event(&Event::EndMap)).what, StreamWhat::Unbalanced);
    err(writer.event(&Event::Float(f64::INFINITY)));
    ok(writer.event(&Event::Bool(true)));
    ok(writer.event(&Event::EndMap));
    assert_eq!(err(writer.event(&Event::Null)).what, StreamWhat::AfterEnd);
    ok(writer.finish());
    assert_eq!(out.as_str(), r#"{"a":true}"#);
}

/// A value from the tape, `depth` levels at most.
fn draw_value(tape: &Tape, depth: u32) -> V {
    let kinds: u8 = if depth == 0 { 4 } else { 6 };
    match tape.int_in(0u8..=kinds, "kind") {
        0 => Value::Null,
        1 => Value::Bool(tape.coin("bool")),
        2 => match tape.coin("signed") {
            true => Value::Int(Int::from_i64(tape.int_in(i64::MIN..=i64::MAX, "i64"))),
            false => Value::Int(Int::from_u64(tape.int_in(0..=u64::MAX, "u64"))),
        },
        3 => Value::Float(tape.f64_finite("float")),
        4 => Value::Text(String::from_str_in(&tape.text(0..=8, "text"), heap())),
        5 => {
            let items = tape.vec(0..=4, "list", |t| draw_value(t, depth - 1));
            V::array_from(items, heap())
        }
        _ => {
            let mut map = Map::new_in(heap());
            for (key, value) in tape.vec(0..=4, "map", |t| (t.text_from("ab\"\\\u{1}é", 0..=3, "key"), draw_value(t, depth - 1))) {
                map.insert(String::from_str_in(&key, heap()), value);
            }
            Value::Map(map)
        }
    }
}

/// `value` as JSON in `options`, through the planted writer.
fn written(value: &V, options: WriteOptions, plant: impl Planted<JsonPlant>) -> Result<TestString, Broken<TripBroken>> {
    with alloc = heap() {
        let out = to_string_planted(value, options, plant)
            .map_err(|e| Broken::Harness(blaze_own::text::format(heap(), core::format_args!("{e}")).as_str().into()))?;
        Ok(String::from_str_in(out.as_str(), heap()))
    }
}

/// read(write(v)) == v in both styles, and the events copied through the writer give the
/// compact text back.
fn round_trip(tape: &Tape, plant: impl Planted<JsonPlant> + Copy) -> Result<(), Broken<TripBroken>> {
    let v = draw_value(tape, 3);
    for options in [WriteOptions::COMPACT, WriteOptions::PRETTY] {
        let text = written(&v, options, plant)?;
        match read_in(text.as_bytes(), Limits::SHIPPED, heap()) {
            Ok(back) if back == v => {}
            Ok(back) => {
                return Err(Broken::Oracle(TripBroken::Differs {
                    value: blaze_own::text::format(heap(), core::format_args!("{v:?}")),
                    back: blaze_own::text::format(heap(), core::format_args!("{back:?}")),
                }));
            }
            Err(error) => {
                return Err(Broken::Oracle(TripBroken::Unread {
                    value: blaze_own::text::format(heap(), core::format_args!("{v:?}")),
                    text,
                    error,
                }));
            }
        }
    }
    let text = written(&v, WriteOptions::COMPACT, plant)?;
    let mut out = String::new_in(heap());
    let mut writer = Writer::new_in(&mut out, heap());
    let mut reader = Reader::new_in(text.as_bytes(), Limits::SHIPPED, heap())
        .map_err(|e| Broken::Harness(blaze_own::text::format(heap(), core::format_args!("{e}")).as_str().into()))?;
    while let Some(item) = reader.next().map_err(|error| Broken::Oracle(TripBroken::Reader { error }))? {
        writer.event(&item.event).map_err(|error| Broken::Oracle(TripBroken::Writer { error }))?;
    }
    writer.finish().map_err(|error| Broken::Oracle(TripBroken::Writer { error }))?;
    if out.as_str() != text.as_str() {
        return Err(Broken::Oracle(TripBroken::Events { events: out, text }));
    }
    Ok(())
}

/// The round trip's invariants, each its own value (D165: a control names one by pattern).
#[derive(Clone, PartialEq, Debug)]
enum TripBroken {
    /// The text written for a value was refused by the reader.
    Unread { value: TestString, text: TestString, error: Error },
    /// The value read back is not the one written.
    Differs { value: TestString, back: TestString },
    /// The event reader refused text `read_in` took.
    Reader { error: Error },
    /// The event writer refused the reader's events.
    Writer { error: StreamError },
    /// The reader's events through the writer gave other text.
    Events { events: TestString, text: TestString },
}

impl fmt::Display for TripBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TripBroken::Unread { value, text, error } => write!(f, "the round trip of {value} wrote {text:?}: {error}"),
            TripBroken::Differs { value, back } => write!(f, "the round trip of {value} gave {back}"),
            TripBroken::Reader { error } => write!(f, "the round trip's reader: {error}"),
            TripBroken::Writer { error } => write!(f, "the round trip's writer: {error:?}"),
            TripBroken::Events { events, text } => write!(f, "the round trip of events gave {events:?}, not {text:?}"),
        }
    }
}

blaze_sim::plants! {
    /// The bugs planted in the writer, each with the invariant that must catch it.
    enum TripPlant breaks TripBroken {
        /// The writer as it is.
        None,
        /// A bare `"` ends its string early: the rest is refused, or (when the rest of the text
        /// reads as more JSON, `a","b` in a map's value) read as another value.
        QuoteUnescaped => TripBroken::Unread { .. } | TripBroken::Differs { .. },
    }
}

impl TripPlant {
    /// The writer's plant this control plants.
    fn planted(self) -> JsonPlant {
        match self {
            TripPlant::None => JsonPlant::None,
            TripPlant::QuoteUnescaped => JsonPlant::QuoteUnescaped,
        }
    }
}

#[test]
fn the_round_trip_holds() {
    check(Config::cases(400), |tape| round_trip(tape, NoPlant));
}

#[test]
fn every_writer_plant_is_caught_by_its_invariant() {
    controls(Config::cases(400), |tape, plant: TripPlant| round_trip(tape, plant.planted()));
}

// The reader's caps (D165): drawn down to their least legal values, each reached.

impl blaze_sim::Limits for Limits {
    const SHIPPED: Limits = Limits::SHIPPED;

    fn draw(tape: &Tape) -> Limits {
        Limits {
            most_bytes: tape.limit(Limits::SHIPPED.most_bytes, Limits::SMALLEST.most_bytes, "most bytes"),
            most_depth: tape.limit(Limits::SHIPPED.most_depth, Limits::SMALLEST.most_depth, "most depth"),
            most_number_len: tape.limit(
                Limits::SHIPPED.most_number_len,
                Limits::SMALLEST.most_number_len,
                "most number length",
            ),
            duplicates: Limits::SHIPPED.duplicates,
        }
    }
}

blaze_sim::points! {
    /// Where the reader's limits simulation has to get.
    enum CapPoint {
        /// A text was refused for passing `most_bytes`.
        TooLarge,
        /// A list or map was refused for passing `most_depth`.
        TooDeep,
        /// A number was refused for passing `most_number_len`.
        NumberTooLong,
    }
}

/// A read held to its drawn limits: refused for a cap only past that cap, and otherwise read.
#[derive(Clone, PartialEq, Eq, Debug)]
enum CapBroken {
    /// Refused as too large at or under `most_bytes`.
    LargeUnder { len: usize, most: usize },
    /// Refused as too deep at or under `most_depth`.
    DeepUnder { depth: usize, most: usize },
    /// Refused as a number too long when none is past `most_number_len`.
    NumberUnder { longest: usize, most: usize },
    /// Read although past a cap, or refused for another reason within all three.
    Wrong { len: usize, depth: usize, longest: usize, limits: Limits, got: TestString },
}

impl fmt::Display for CapBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CapBroken::LargeUnder { len, most } => write!(f, "{len} bytes refused as past a cap of {most}"),
            CapBroken::DeepUnder { depth, most } => write!(f, "{depth} deep refused as past a cap of {most}"),
            CapBroken::NumberUnder { longest, most } => {
                write!(f, "a number refused as past a cap of {most} when the longest is {longest} bytes")
            }
            CapBroken::Wrong { len, depth, longest, limits, got } => {
                write!(f, "{len} bytes {depth} deep, numbers up to {longest} bytes, under {limits:?}: {got}")
            }
        }
    }
}

/// How deeply `v`'s lists and maps nest: 0 for a scalar.
fn depth_of(v: &V) -> usize {
    match v {
        Value::List(list) => 1 + list.iter().map(depth_of).max().unwrap_or(0),
        Value::Map(map) => 1 + map.iter().map(|(_, v)| depth_of(v)).max().unwrap_or(0),
        Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_) | Value::Text(_) | Value::Bytes(_) => 0,
    }
}

/// The bytes of the longest number in `v` as the writer writes it: 0 for none.
fn longest_number(v: &V) -> usize {
    match v {
        Value::Int(_) | Value::Float(_) => compact(v).len(),
        Value::List(list) => list.iter().map(longest_number).max().unwrap_or(0),
        Value::Map(map) => map.iter().map(|(_, v)| longest_number(v)).max().unwrap_or(0),
        Value::Null | Value::Bool(_) | Value::Text(_) | Value::Bytes(_) => 0,
    }
}

fn caps(tape: &Tape) -> Result<(), Broken<CapBroken>> {
    let limits: Limits = tape.limits();
    let v = draw_value(tape, 3);
    let text = compact(&v);
    let (len, depth, longest) = (text.len(), depth_of(&v), longest_number(&v));
    let wrong = |got: TestString| Broken::Oracle(CapBroken::Wrong { len, depth, longest, limits, got });
    match read_in(text.as_bytes(), limits, heap()) {
        Err(Error { what: What::TooLarge { .. }, .. }) => {
            tape.reach(CapPoint::TooLarge);
            match len > limits.most_bytes {
                true => Ok(()),
                false => Err(Broken::Oracle(CapBroken::LargeUnder { len, most: limits.most_bytes })),
            }
        }
        Err(Error { what: What::TooDeep { .. }, .. }) => {
            tape.reach(CapPoint::TooDeep);
            match depth > limits.most_depth {
                true => Ok(()),
                false => Err(Broken::Oracle(CapBroken::DeepUnder { depth, most: limits.most_depth })),
            }
        }
        Err(Error { what: What::NumberTooLong { .. }, .. }) => {
            tape.reach(CapPoint::NumberTooLong);
            match longest > limits.most_number_len {
                true => Ok(()),
                false => Err(Broken::Oracle(CapBroken::NumberUnder { longest, most: limits.most_number_len })),
            }
        }
        Err(error) => Err(wrong(blaze_own::text::format(heap(), core::format_args!("{error}")))),
        Ok(_) if len > limits.most_bytes || depth > limits.most_depth || longest > limits.most_number_len => {
            Err(wrong(String::from_str_in("read", heap())))
        }
        Ok(_) => Ok(()),
    }
}

#[test]
fn the_reader_holds_each_drawn_cap_and_reaches_it() {
    check(Config::cases(400).must_reach_points(<CapPoint as Point>::IDS), caps);
}

/// Render a shape without retaining any references to the sample.
struct Render;

impl crate::ShapeBuilder for Render {
    type Type = TestString;

    fn boolean(&self) -> TestString {
        String::from_str_in("bool", heap())
    }

    fn integer(&self) -> TestString {
        String::from_str_in("Int", heap())
    }

    fn float(&self) -> TestString {
        String::from_str_in("f64", heap())
    }

    fn text(&self) -> TestString {
        String::from_str_in("String", heap())
    }

    fn list(&self, item: TestString) -> TestString {
        blaze_own::format_in!(heap(), "Vec<{item}>")
    }

    fn option(&self, inner: TestString) -> TestString {
        blaze_own::format_in!(heap(), "Option<{inner}>")
    }

    fn record(&self, fields: &[(&str, TestString)]) -> TestString {
        let mut out = String::from_str_in("{", heap());
        for (i, (name, ty)) in fields.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            blaze_own::format_into!(&mut out, "{name}: {ty}");
        }
        out.push_str("}");
        out
    }
}

#[test]
fn sample_unifies_nested_rows_before_deciding_optional_fields() {
    let sample = r#"[[],[{"x":null,"z":true},{"x":1,"y":"a"},{"x":2,"z":false}]]"#;
    let ty = ok(crate::shape_in(sample, &Render, heap()));
    assert_eq!(ty.as_str(), "Vec<Vec<{x: Option<Int>, y: Option<String>, z: Option<bool>}>>");
}

#[test]
fn sample_reports_the_conflicting_element_and_missing_evidence() {
    let sample = r#"[{"a.b":[1]},{"a.b":[2,false]}]"#;
    let crate::SampleError::Mixed { path, expected, found } = err(crate::shape_in(sample, &Render, heap()))
    else { panic!("expected conflicting kinds") };
    assert_eq!(path.as_str(), r#"$[1]["a.b"][1]"#);
    assert_eq!(expected, blaze_data::Kind::Int);
    assert_eq!(found, blaze_data::Kind::Bool);
    for sample in ["[]", "[null]", r#"{"name":null}"#] {
        assert!(matches!(crate::shape_in(sample, &Render, heap()), Err(crate::SampleError::NoEvidence { .. })));
    }
    assert!(matches!(
        crate::shape_in("[\n,]", &Render, heap()),
        Err(crate::SampleError::Syntax { line: 2, column: 1, .. })
    ));
}
