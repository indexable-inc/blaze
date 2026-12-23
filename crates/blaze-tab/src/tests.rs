//! Comprehensive tests for `blaze-tab`: lossless round-trip across all `Value` variants,
//! homogeneous and sparse union-schema tables (`_` vs `null` fidelity), comments and optional
//! commas, typed `FromValue`/`ToValue` API, adversarial error and depth tests, and a 50-item
//! CI diagnostic byte-size comparison against compact JSON (`blaze-json`).

use core::alloc::Allocator;

use blaze_data::{Cursor, FromValue, Int, Map, ShapeError, ToValue, Value};
use blaze_own::{Alloc, DropWith, Int as _, String, cap};

use crate::{
    Duplicates, Expected, FromTabError, KeyOrder, Limits, ReadError, Style, TableMode, What, WriteError, WriteOptions,
    WriteWhat, line_col, read, read_typed, write, write_pretty, write_typed, write_typed_pretty, write_with,
};

fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

type V = Value<Alloc<'static>>;

#[track_caller]
fn ok<#[blaze::linear] T, E: core::fmt::Debug>(result: Result<T, E>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("expected success, got {error:?}"),
    }
}

#[track_caller]
fn failure<T: core::fmt::Debug, E>(result: Result<T, E>) -> E {
    match result {
        Err(error) => error,
        Ok(value) => panic!("expected error, got {value:?}"),
    }
}

fn parse(text: &str) -> V {
    match read(text.as_bytes(), Limits::SHIPPED, heap()) {
        Ok(v) => v,
        Err(err) => panic!("failed to parse {text:?}: {err}"),
    }
}

fn refuse(bytes: &[u8]) -> ReadError<Alloc<'static>> {
    failure(read(bytes, Limits::SHIPPED, heap()))
}

fn round_trip(v: &V) -> String<Alloc<'static>> {
    let text = ok(write(v, heap()));
    with alloc = heap() {
        let mut appended = cap::String::new();
        appended.push_str("prefix:");
        ok(crate::write_into(v, &mut appended, WriteOptions::COMPACT));
        assert_eq!(appended.as_str().strip_prefix("prefix:"), Some(text.as_str()));
        appended.free();
    };
    let back = ok(read(text.as_bytes(), Limits::SHIPPED, heap()));
    assert_eq!(&back, v, "compact round-trip mismatch; text:\n{}", text.as_str());

    let pretty = ok(write_pretty(v, heap()));
    let back_pretty = ok(read(pretty.as_bytes(), Limits::SHIPPED, heap()));
    assert_eq!(&back_pretty, v, "pretty round-trip mismatch; text:\n{}", pretty.as_str());
    text
}

#[test]
fn lossless_round_trip_all_value_variants() {
    let a = heap();
    let mut root = Map::new_in(a);
    root.insert(String::from_str_in("null_val", a), V::Null);
    root.insert(String::from_str_in("bool_t", a), V::Bool(true));
    root.insert(String::from_str_in("bool_f", a), V::Bool(false));
    root.insert(String::from_str_in("int_zero", a), V::Int(Int::from_u64(0)));
    root.insert(String::from_str_in("int_min", a), V::Int(Int::from_i64(i64::MIN)));
    root.insert(String::from_str_in("int_max_i64", a), V::Int(Int::from_i64(i64::MAX)));
    root.insert(String::from_str_in("int_max_u64", a), V::Int(Int::from_u64(u64::MAX)));
    root.insert(String::from_str_in("int_exact_53", a), V::Int(Int::from_u64(9_007_199_254_740_993)));
    root.insert(String::from_str_in("float_pos_zero", a), V::Float(0.0));
    root.insert(String::from_str_in("float_neg_zero", a), V::Float(-0.0));
    root.insert(String::from_str_in("float_nan", a), V::Float(f64::NAN));
    root.insert(String::from_str_in("float_inf", a), V::Float(f64::INFINITY));
    root.insert(String::from_str_in("float_neg_inf", a), V::Float(f64::NEG_INFINITY));
    root.insert(String::from_str_in("float_min_pos", a), V::Float(f64::MIN_POSITIVE));
    root.insert(String::from_str_in("float_max", a), V::Float(f64::MAX));
    root.insert(String::from_str_in("float_min", a), V::Float(f64::MIN));
    root.insert(String::from_str_in("bytes_empty", a), V::bytes_from([], a));
    root.insert(String::from_str_in("bytes_all", a), V::bytes_from(0u8..=255, a));
    root.insert(String::from_str_in("text_bare", a), V::Text(String::from_str_in("src/main.rs", a)));
    root.insert(String::from_str_in("text_url", a), V::Text(String::from_str_in("http://localhost:8080/v1", a)));
    root.insert(String::from_str_in("text_empty", a), V::Text(String::from_str_in("", a)));
    root.insert(String::from_str_in("text_spaces", a), V::Text(String::from_str_in("mismatched types", a)));
    root.insert(String::from_str_in("text_reserved_null", a), V::Text(String::from_str_in("null", a)));
    root.insert(String::from_str_in("text_reserved_true", a), V::Text(String::from_str_in("true", a)));
    root.insert(String::from_str_in("text_reserved_false", a), V::Text(String::from_str_in("false", a)));
    root.insert(String::from_str_in("text_reserved_inf", a), V::Text(String::from_str_in("inf", a)));
    root.insert(String::from_str_in("text_reserved_nan", a), V::Text(String::from_str_in("nan", a)));
    root.insert(String::from_str_in("text_reserved_absent", a), V::Text(String::from_str_in("_", a)));
    root.insert(String::from_str_in("text_hex_lookalike", a), V::Text(String::from_str_in("0x[deadbeef]", a)));
    root.insert(String::from_str_in("text_date_like", a), V::Text(String::from_str_in("2026-11-23", a)));
    root.insert(String::from_str_in("text_escapes", a), V::Text(String::from_str_in("\"\\\n\r\t\0\u{8}\u{c}\u{1b}é😀", a)));
    root.insert(String::from_str_in("key:with:colon", a), V::Int(Int::from_u64(7)));
    root.insert(String::from_str_in("null", a), V::Text(String::from_str_in("key_named_null", a)));
    root.insert(String::from_str_in("_", a), V::Text(String::from_str_in("key_named_underscore", a)));
    root.insert(String::from_str_in("empty_list", a), V::empty_array(a));
    root.insert(String::from_str_in("empty_map", a), V::Map(Map::new_in(a)));
    root.insert(
        String::from_str_in("mixed_list", a),
        V::array(a)
            .value(V::Null)
            .item(&true)
            .item(&false)
            .item(&-42i64)
            .item(&3.5f64)
            .item("hi there")
            .item("bare_id")
            .value(V::empty_array(a))
            .value(V::empty_object(a))
            .build(),
    );

    let v = V::Map(root);
    let compact = round_trip(&v);
    assert!(compact.as_str().contains("float_nan:nan"));
    assert!(compact.as_str().contains("float_inf:inf"));
    assert!(compact.as_str().contains("float_neg_inf:-inf"));
    assert!(compact.as_str().contains("float_neg_zero:-0.0"));
    assert!(compact.as_str().contains("bytes_empty:0x[]"));
    assert!(compact.as_str().contains("text_bare:src/main.rs"));
    assert!(compact.as_str().contains("text_reserved_absent:\"_\""));
    assert!(compact.as_str().contains("\"key:with:colon\":7"));
    assert!(compact.as_str().contains("\"null\":key_named_null"));
    assert!(compact.as_str().contains("\"_\":key_named_underscore"));
}

#[test]
fn numeric_separators_hex_formatting_and_string_ergonomics() {
    assert_eq!(parse("1_000_000").as_u64(), Some(1_000_000));
    assert_eq!(parse("-1_000_000").as_i64(), Some(-1_000_000));
    assert_eq!(parse("18_446_744_073_709_551_615").as_u64(), Some(u64::MAX));
    assert_eq!(parse("1_234.5_0").as_f64(), Some(1234.5));
    assert_eq!(parse("1_0e+1_0").as_f64(), Some(10e10));
    assert_eq!(parse("-0.0").as_f64().map(f64::to_bits), Some((-0.0f64).to_bits()));

    // Hex bytes accept whitespace, underscores, and mixed case; canonical write is lowercase compact.
    let bytes = parse("0x[DE AD_be\n\tef 00 FF]");
    assert_eq!(bytes.as_bytes(), Some(&[0xDE, 0xAD, 0xBE, 0xEF, 0x00, 0xFF][..]));
    assert_eq!(ok(write(&bytes, heap())).as_str(), "0x[deadbeef00ff]");

    // Unicode escapes (both Rust `\u{...}` and JSON `\uXXXX` surrogate pairs), line continuation, and triple quotes.
    assert_eq!(parse(r#""\u{1F600} \uD83D\uDE00 \0""#).as_str(), Some("😀 😀 \0"));
    assert_eq!(parse("\"hello \\\n    world\"").as_str(), Some("hello world"));
    assert_eq!(parse("\"hello \\ \t\r\n    world\"").as_str(), Some("hello world"));
    assert_eq!(refuse(b"\"a\\ b\"").what, What::BadEscape { found: ' ' });
    assert_eq!(parse("\"\"\"\nline 1\n\"quoted\" line 2\"\"\"").as_str(), Some("line 1\n\"quoted\" line 2"));
    assert_eq!(parse("\"\"\"ends with \"\"\"\"").as_str(), Some("ends with \""));
}

#[test]
fn homogeneous_table_pretty_and_compact() {
    let a = heap();
    let v = V::array_from(
        [
            V::record(a)
                .field("kind", "error")
                .field("file", "src/main.rs")
                .field("line", &12)
                .field("col", &5)
                .field("message", "mismatched types")
                .build(),
            V::record(a)
                .field("kind", "warning")
                .field("file", "Cargo.toml")
                .field("line", &8)
                .field("col", &1)
                .field("message", "unused dep")
                .build(),
        ],
        a,
    );

    let pretty_insertion = ok(write_with(
        &v,
        WriteOptions { style: Style::Pretty { indent: 2 }, keys: KeyOrder::Insertion, ..WriteOptions::PRETTY },
        a,
    ));

    assert_eq!(
        pretty_insertion.as_str(),
        "[[kind file line col message];\n  [error src/main.rs 12 5 \"mismatched types\"]\n  [warning Cargo.toml 8 1 \"unused dep\"]]"
    );

    let back = parse(pretty_insertion.as_str());
    assert_eq!(back, v);

    // Single-row list of maps also compresses to a table.
    let one = V::array_from([V::record(a).field("a", &1).field("b", "ok").build()], a);
    let one_text = round_trip(&one);
    assert_eq!(one_text.as_str(), "[[a b];[1 ok]]");

    // TableMode::Off writes standard map list instead.
    let off = ok(write_with(&one, WriteOptions { tables: TableMode::Off, ..WriteOptions::COMPACT }, a));
    assert_eq!(off.as_str(), "[{a:1 b:ok}]");
    assert_eq!(parse(off.as_str()), one);
}

#[test]
fn sparse_union_schema_table_distinguishes_absent_from_null_and_underscore_text() {
    let a = heap();
    let v = V::array_from(
        [
            V::record(a).field("id", &1).field("msg", "ok").build(),
            V::record(a).field("id", &2).field("msg", "warn").entry("note", V::Null).build(),
            V::record(a).field("id", &3).field("msg", "fix").field("note", "use &str").build(),
            V::record(a).field("id", &4).field("msg", "literal").field("note", "_").build(),
        ],
        a,
    );

    let compact = round_trip(&v);
    assert_eq!(
        compact.as_str(),
        "[[id msg note];[1 ok _] [2 warn null] [3 fix \"use &str\"] [4 literal \"_\"]]"
    );

    let parsed = parse(compact.as_str());
    let Some([first, second, third, fourth]) = parsed.as_list() else {
        panic!("expected four rows");
    };
    // Row 0: `note` MUST be absent (not present as null!)
    assert!(first.as_map().is_some_and(|map| !map.contains_key("note")));
    // Row 1: `note` MUST be present with Value::Null
    assert_eq!(second.get("note"), Some(&V::Null));
    // Row 2: `note` is "use &str"
    assert_eq!(third.get("note").and_then(Value::as_str), Some("use &str"));
    // Row 3: `note` is literal string "_"
    assert_eq!(fourth.get("note").and_then(Value::as_str), Some("_"));

    // TableMode::HomogeneousOnly does NOT compress sparse rows.
    let nuon_style =
        ok(write_with(&v, WriteOptions { tables: TableMode::HomogeneousOnly, ..WriteOptions::COMPACT }, a));
    assert!(nuon_style.as_str().starts_with("[{"));
    assert_eq!(parse(nuon_style.as_str()), v);

    // Completely disjoint schemas (0 shared keys) stay as maps even under TableMode::Auto.
    let disjoint = V::array_from(
        [
            V::record(a).field("a", &1).build(),
            V::record(a).field("b", &2).build(),
        ],
        a,
    );
    let disjoint_text = round_trip(&disjoint);
    assert_eq!(disjoint_text.as_str(), "[{a:1} {b:2}]");

    // Very sparse schema (< 50% coverage: 5 present out of 12 cells = 41.7%) stays as maps.
    let too_sparse = V::array_from(
        [
            V::record(a).field("k", &1).field("a", &1).build(),
            V::record(a).field("k", &2).field("b", &2).build(),
            V::record(a).field("k", &3).field("c", &3).field("d", &4).build(),
        ],
        a,
    );
    let too_sparse_text = round_trip(&too_sparse);
    assert!(too_sparse_text.as_str().starts_with("[{"));

    // Empty maps list stays as maps `[{} {}]`.
    let empties = V::array_from([V::empty_object(a), V::empty_object(a)], a);
    let empties_text = round_trip(&empties);
    assert_eq!(empties_text.as_str(), "[{} {}]");
}

#[test]
fn sparse_rows_clear_cells_after_nested_values() {
    let rows = parse("[[z a];[[1] 2] [_ _] [3 _]]");
    assert_eq!(round_trip(&rows).as_str(), "[[a z];[2 [1]] [_ _] [_ 3]]");
    let options = WriteOptions { keys: KeyOrder::Insertion, ..WriteOptions::COMPACT };
    assert_eq!(ok(write_with(&rows, options, heap())).as_str(), "[[z a];[[1] 2] [_ _] [3 _]]");
    let err = refuse(br#"[[z a "\u0061"];]"#);
    assert_eq!(err.what, What::DuplicateColumn);
    assert_eq!(err.at, 6);
}

#[test]
fn nested_tables_in_tables_and_nested_lists() {
    let a = heap();
    let items = V::array_from(
        [
            V::record(a).field("sku", "A1").field("qty", &2).build(),
            V::record(a).field("sku", "B2").field("qty", &5).field("gift", &true).build(),
        ],
        a,
    );
    let v = V::array_from(
        [
            V::record(a)
                .field("order", "ord-1")
                .entry("items", items)
                .build(),
            V::record(a).field("order", "ord-2").build(),
        ],
        a,
    );

    let compact = round_trip(&v);
    assert!(compact.as_str().contains("[[gift qty sku];"));
    assert!(compact.as_str().contains("[_ ord-2]"));

    // Nested regular lists `[[a b] [c d]]` and `[[] []]` are NOT mistaken for tables.
    let nested_lists = V::array_from(
        [
            V::array(a).item("a").item("b").build(),
            V::array(a).item("c").item("d").build(),
        ],
        a,
    );
    let nl_text = round_trip(&nested_lists);
    assert_eq!(nl_text.as_str(), "[[a b] [c d]]");

    // A table wrapped directly inside an outer list `[[[x]; [1]]]`.
    let wrapped_table = parse("[[[x]; [1]]]");
    assert_eq!(wrapped_table, V::array_from([V::array_from([V::record(a).field("x", &1).build()], a)], a));
}

#[test]
fn comments_and_optional_commas_everywhere() {
    let input = r#"
    # Top-level comment
    {
        # Map comment
        tags: [alpha, beta, gamma,] # trailing comma in list
        meta: { a: 1, b: 2, } # trailing comma in map
        rows: [
            [
                id,   # first col
                name, # second col
            ]; # header end
            [1, alice,], # first row
            [2, _,],     # second row with absent name
        ],
    } # EOF comment without newline"#;

    let v = parse(input);
    let a = heap();
    let rows = V::array_from(
        [
            V::record(a).field("id", &1).field("name", "alice").build(),
            V::record(a).field("id", &2).build(),
        ],
        a,
    );
    assert_eq!(
        v,
        V::record(a)
            .entry("tags", V::array(a).item("alpha").item("beta").item("gamma").build())
            .entry("meta", V::record(a).field("a", &1).field("b", &2).build())
            .entry("rows", rows)
            .build()
    );
}

struct Diagnostic<A: Allocator> {
    kind: String<A>,
    file: String<A>,
    line: u32,
    col: u32,
    message: String<A>,
    code: Option<String<A>>,
    suggestion: Option<String<A>>,
}

impl<A: Allocator + Clone> FromValue<A> for Diagnostic<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        c.fields(|f| {
            Ok(Self {
                kind: f.take("kind")?,
                file: f.take("file")?,
                line: f.take("line")?,
                col: f.take("col")?,
                message: f.take("message")?,
                code: f.take_opt("code")?,
                suggestion: f.take_opt("suggestion")?,
            })
        })
    }
}

impl<A: Allocator + Clone> ToValue<A> for Diagnostic<A> {
    fn to_value(&self, alloc: A) -> Value<A> {
        Value::record(alloc)
            .field("kind", &self.kind)
            .field("file", &self.file)
            .field("line", &self.line)
            .field("col", &self.col)
            .field("message", &self.message)
            .opt_field("code", &self.code)
            .opt_field("suggestion", &self.suggestion)
            .build()
    }
}

struct Diagnostics<'a>([Diagnostic<Alloc<'a>>; 2]);

impl<'a> FromValue<Alloc<'a>> for Diagnostics<'a> {
    fn from_value(c: &Cursor<'_, '_, Alloc<'a>>) -> Result<Self, ShapeError<Alloc<'a>>> {
        if c.list()?.len() != 2 {
            return Err(c.invalid("Diagnostics", &"expected two diagnostics"));
        }
        Ok(Self([c.index(0)?.get()?, c.index(1)?.get()?]))
    }
}

#[test]
fn typed_api_round_trip_and_strict_errors() {
    let a = heap();
    with alloc = a {
        let mut list = cap::Vec::new();
        list.push(Diagnostic {
            kind: String::from_str_in("error", a),
            file: String::from_str_in("src/lib.rs", a),
            line: 42,
            col: 9,
            message: String::from_str_in("mismatched types", a),
            code: Some(String::from_str_in("E0308", a)),
            suggestion: None,
        });
        list.push(Diagnostic {
            kind: String::from_str_in("warning", a),
            file: String::from_str_in("src/read.rs", a),
            line: 108,
            col: 5,
            message: String::from_str_in("unused variable", a),
            code: None,
            suggestion: Some(String::from_str_in("prefix with `_`", a)),
        });

        let compact = ok(write_typed(list.as_slice(), a));
        let pretty = ok(write_typed_pretty(list.as_slice()));
        assert!(compact.as_str().starts_with("[["));
        assert!(pretty.as_str().contains('\n'));
        pretty.free();
        let shallow = WriteOptions { most_depth: 1, ..WriteOptions::COMPACT };
        match crate::write_typed_with(list.as_slice(), shallow) {
            Err(err) => assert_eq!(err.what, WriteWhat::TooDeep { most: 1 }),
            Ok(text) => {
                text.drop_with(a);
                panic!("typed writer exceeded the depth limit");
            }
        }

        list.free();
        let Diagnostics([error, warning]) = ok(read_typed(compact.as_bytes(), Limits::SHIPPED, a));
        assert_eq!(error.code.as_ref().map(String::as_str), Some("E0308"));
        assert!(error.suggestion.is_none());
        assert!(warning.code.is_none());
        assert_eq!(warning.suggestion.as_ref().map(String::as_str), Some("prefix with `_`"));
    };

    // Unknown field is strictly refused with ShapeError.
    let bad_field = read_typed::<Diagnostic<Alloc<'static>>>(
        b"{kind: error file: a.rs line: 1 col: 1 message: hi extra: 9}",
        Limits::SHIPPED,
        a,
    );
    assert!(matches!(bad_field, Err(FromTabError::Shape(_))));

    // Wrong kind is strictly refused with ShapeError.
    let bad_kind = read_typed::<Diagnostic<Alloc<'static>>>(
        b"{kind: error file: a.rs line: not_a_num col: 1 message: hi}",
        Limits::SHIPPED,
        a,
    );
    assert!(matches!(bad_kind, Err(FromTabError::Shape(_))));

    // Syntax error maps to FromTabError::Syntax.
    let bad_syntax = read_typed::<Diagnostic<Alloc<'static>>>(b"{kind:", Limits::SHIPPED, a);
    assert!(matches!(bad_syntax, Err(FromTabError::Syntax(_))));
}

#[test]
fn adversarial_errors_report_offset_line_col_and_path() {
    // Invalid UTF-8
    let err = refuse(b"\"ok\xff\"");
    assert_eq!(err.what, What::Utf8);
    assert_eq!((err.at, err.line, err.col), (3, 1, 4));
    assert_eq!(refuse(b"\"\xc0\x80\"").what, What::Utf8); // Overlong NUL.
    assert_eq!(refuse(b"\"\xed\xa0\x80\"").what, What::Utf8); // Encoded U+D800.

    // TooLarge
    let too_big = failure(read(b"[1 2 3]", Limits { most_bytes: 3, ..Limits::SHIPPED }, heap()));
    assert_eq!(too_big.what, What::TooLarge { len: 7, most: 3 });

    // Duplicate key in nested map reports exact path and line:col!
    let dup = refuse(b"{\n  outer: {\n    k: 1\n    k: 2\n  }\n}");
    assert_eq!(dup.what, What::DuplicateKey);
    assert_eq!(dup.path.as_str(), "outer.k");
    assert_eq!((dup.line, dup.col), (4, 5));
    let rendered = blaze_own::text::format(heap(), core::format_args!("{dup}"));
    assert!(rendered.as_str().contains("4:5") && rendered.as_str().contains("outer.k"));

    // Duplicates::LastWins accepts duplicate keys.
    let last_wins = ok(read(
        b"{a: 1 a: 2}",
        Limits { duplicates: Duplicates::LastWins, ..Limits::SHIPPED },
        heap(),
    ));
    assert_eq!(last_wins.get("a").and_then(Value::as_u64), Some(2));

    // Duplicate table column
    let dup_col = refuse(b"{tbl: [[a b a]; [1 2 3]]}");
    assert_eq!(dup_col.what, What::DuplicateColumn);
    assert_eq!(dup_col.path.as_str(), "tbl.a");
    let nested = refuse(r#"{tbl:[[first next];[[["é"];[1]] {a:1 a:2}]]}"#.as_bytes());
    assert_eq!(nested.what, What::DuplicateKey);
    assert_eq!(nested.path.as_str(), "tbl[0].next.a");
    let inner = refuse(br#"{tbl:[[first next];[0 [[x y];[_]]]]}"#);
    assert_eq!(inner.what, What::RowArity { row: 0, expected: 2, found: 1 });
    assert_eq!(inner.path.as_str(), "tbl[0].next[0].y");
    let after = refuse(br#"{tbl:[[first next];[[[""];[1]] _] [2]]}"#);
    assert_eq!(after.what, What::RowArity { row: 1, expected: 2, found: 1 });
    assert_eq!(after.path.as_str(), "tbl[1].next");
    assert_eq!(refuse(br#"[[a "\u0061"]; [1 2]]"#).what, What::DuplicateColumn);

    // Empty table header
    let empty_hdr = refuse(b"[[]; []]");
    assert_eq!(empty_hdr.what, What::EmptyTableHeader);

    // Row arity mismatch: too few cells
    let too_few = refuse(b"{rows: [[a b c]; [1 2 3] [4 5]]}");
    assert_eq!(too_few.what, What::RowArity { row: 1, expected: 3, found: 2 });
    assert_eq!(too_few.path.as_str(), "rows[1].c");
    assert_eq!(refuse(b"[[a b]; [_]]").what, What::RowArity { row: 0, expected: 2, found: 1 });

    // Row arity mismatch: too many cells
    let too_many = refuse(b"[[a b]; [1 2 3]]");
    assert_eq!(too_many.what, What::RowArity { row: 0, expected: 2, found: 3 });

    // Absent sentinel outside table
    assert_eq!(refuse(b"_").what, What::AbsentOutsideTable);
    assert_eq!(refuse(b"[_]").what, What::AbsentOutsideTable);
    assert_eq!(refuse(b"{a: _}").what, What::AbsentOutsideTable);

    // Reserved keyword as bare key/column
    assert_eq!(refuse(b"{null: 1}").what, What::ReservedKey);
    assert_eq!(refuse(b"[[_]; [1]]").what, What::ReservedKey);

    // Unclosed containers and strings
    assert_eq!(refuse(b"[1 2").what, What::End { expected: Expected::SeparatorOrEndList });
    assert_eq!(refuse(b"{a: 1").what, What::End { expected: Expected::SeparatorOrEndMap });
    assert_eq!(refuse(b"[[a]; [1]").what, What::End { expected: Expected::SeparatorOrEndTable });
    assert_eq!(refuse(b"0x[ab").what, What::End { expected: Expected::EndBytes });
    assert_eq!(refuse(b"\"abc").what, What::End { expected: Expected::Quote });
    assert_eq!(refuse(b"\"\"\"abc").what, What::End { expected: Expected::TripleQuote });

    // Bad escapes and control characters
    assert_eq!(refuse(br#""\x""#).what, What::BadEscape { found: 'x' });
    assert_eq!(refuse(br#""\u{}""#).what, What::InvalidUnicodeEscape);
    assert_eq!(refuse(br#""\u{110000}""#).what, What::InvalidUnicodeEscape);
    assert_eq!(refuse(br#""\u{D800}""#).what, What::InvalidUnicodeEscape);
    assert_eq!(refuse(br#""\uD800""#).what, What::LoneSurrogate);
    assert_eq!(refuse(br#""\uDC00""#).what, What::LoneSurrogate);
    assert_eq!(refuse(b"\"a\nb\"").what, What::Control { byte: b'\n' });

    // Bad numbers
    assert_eq!(refuse(b"01").what, What::LeadingZero);
    assert_eq!(refuse(b"-01").what, What::LeadingZero);
    assert_eq!(refuse(b"1_").what, What::End { expected: Expected::Digit });
    assert_eq!(refuse(b"1__2").what, What::Unexpected { found: '_', expected: Expected::Digit });
    assert_eq!(refuse(b"18446744073709551616").what, What::IntegerOutOfRange);
    assert_eq!(refuse(b"-9223372036854775809").what, What::IntegerOutOfRange);
    assert_eq!(refuse(b"1e400").what, What::FloatOutOfRange);
    let mut long_num = String::new_in(heap());
    long_num.push('1');
    for _ in 0..100 {
        long_num.push('0');
    }
    assert_eq!(refuse(long_num.as_bytes()).what, What::NumberTooLong { most: 100 });

    // Bad hex bytes
    assert_eq!(refuse(b"0x[a]").what, What::OddHexBytes);
    assert_eq!(refuse(b"0x[zz]").what, What::Unexpected { found: 'z', expected: Expected::HexDigit });

    // Missing separators and bad commas
    assert_eq!(refuse(b"[123abc]").what, What::Unexpected { found: 'a', expected: Expected::SeparatorOrEndList });
    assert_eq!(refuse(b"[\"a\"\"b\"]").what, What::Unexpected { found: '"', expected: Expected::SeparatorOrEndList });
    assert_eq!(refuse(b"{a:1b:2}").what, What::Unexpected { found: 'b', expected: Expected::SeparatorOrEndMap });
    assert_eq!(refuse(b"[, 1]").what, What::Unexpected { found: ',', expected: Expected::ValueOrEndList });
    assert_eq!(refuse(b"[1,, 2]").what, What::Unexpected { found: ',', expected: Expected::Value });

    // Trailing tokens
    assert_eq!(refuse(b"1 2").what, What::Unexpected { found: '2', expected: Expected::End });
    assert_eq!(refuse(b"{a: 1} extra").what, What::Unexpected { found: 'e', expected: Expected::End });
    assert_eq!(refuse(b"[[a]; [_]] # done\n[]").what, What::Unexpected { found: '[', expected: Expected::End });

    assert_eq!(line_col(b"", usize::MAX), (1, 1));
    assert_eq!(line_col(b"a\n\n", usize::MAX), (3, 1));
    assert_eq!(line_col("é".as_bytes(), 1), (1, 2));
    // line_col helper checks UTF-8 character columns
    assert_eq!(line_col("a\né😀x".as_bytes(), "a\né😀".len()), (2, 3));
}

#[test]
fn depth_limits_enforced_iteratively_without_stack_overflow() {
    let a = heap();
    let table = "{rows:[[x];[1]]}";
    let err = failure(read(table.as_bytes(), Limits { most_depth: 2, ..Limits::SHIPPED }, a));
    assert_eq!(err.path.as_str(), "rows[0]");
    let options = WriteOptions { most_depth: 2, ..WriteOptions::COMPACT };
    let err = failure(write_with(&parse(table), options, a));
    assert_eq!(err.path(), "rows[0]");

    let nested = parse("{z:0 a:[1 [2]]}");
    for keys in [KeyOrder::Insertion, KeyOrder::Sorted] {
        let err = failure(write_with(&nested, WriteOptions { keys, ..options }, a));
        assert_eq!(err.path(), "a[1]");
    }

    // 129 nested lists exceeds shipped MOST_DEPTH (128).
    let mut deep_129 = String::new_in(a);
    for _ in 0..129 {
        deep_129.push('[');
    }
    for _ in 0..129 {
        deep_129.push(']');
    }
    let err = refuse(deep_129.as_bytes());
    assert_eq!(err.what, What::TooDeep { most: Limits::MOST_DEPTH });

    // Deep nesting (400 levels) succeeds cleanly with raised limit — proves zero recursion!
    let depth = 400usize;
    let mut deep = String::new_in(a);
    for _ in 0..depth {
        deep.push('[');
    }
    deep.push('1');
    for _ in 0..depth {
        deep.push(']');
    }
    let v = ok(read(deep.as_bytes(), Limits { most_depth: depth, ..Limits::SHIPPED }, a));

    // Writer enforces most_depth with a typed WriteError naming the path.
    let w_err: WriteError<Alloc<'static>> =
        failure(write_with(&v, WriteOptions { most_depth: 5, ..WriteOptions::COMPACT }, a));
    assert_eq!(w_err.what, WriteWhat::TooDeep { most: 5 });
    assert_eq!(w_err.path(), "[0][0][0][0][0]");

    // Writer succeeds at 400 levels without stack overflow.
    let written = ok(write_with(&v, WriteOptions { most_depth: depth, ..WriteOptions::COMPACT }, a));
    assert_eq!(written.as_str(), deep.as_str());
    let pretty = ok(write_with(&v, WriteOptions { most_depth: depth, ..WriteOptions::PRETTY }, a));
    for (level, line) in pretty.as_str().lines().take(depth + 1).enumerate() {
        assert_eq!(line.len(), 2 * level + 1);
    }
    assert_eq!(pretty.as_str().lines().nth(depth).map(str::trim_start), Some("1"));
}

#[test]
fn benchmark_50_ci_diagnostics_at_least_40_percent_smaller_than_compact_json() {
    let a = heap();
    let packages = ["blaze-typeck", "blaze-solve", "blaze-zir", "blaze-emit", "blaze-cli"];
    let files = [
        "src/infer.rs",
        "src/canonical.rs",
        "src/body.rs",
        "src/aarch64.rs",
        "src/main.rs",
    ];
    let rules = ["type_mismatch", "borrow_conflict", "missing_trait", "unused_var", "non_exhaustive"];
    let messages = [
        "mismatched types",
        "double mutable borrow",
        "trait bound unsatisfied",
        "unused variable",
        "missing match arm",
    ];
    let codes = ["E0308", "E0499", "E0277", "E0004"];
    let suggestions = ["use try_from", "prefix with _", "add missing arm"];

    let rows = (0usize..50).map(|i| {
        let mut row = Map::new_in(a);
        let severity = if i % 4 == 0 { "warning" } else { "error" };
        row.insert(String::from_str_in("severity", a), V::Text(String::from_str_in(severity, a)));
        row.insert(String::from_str_in("package", a), V::Text(String::from_str_in(packages[i % packages.len()], a)));
        row.insert(String::from_str_in("file", a), V::Text(String::from_str_in(files[i % files.len()], a)));
        let index = i.widen_to::<u64>();
        row.insert(String::from_str_in("line", a), V::Int(Int::from_u64(10 + index * 7)));
        row.insert(String::from_str_in("col", a), V::Int(Int::from_u64(1 + (index * 3) % 80)));
        row.insert(String::from_str_in("rule", a), V::Text(String::from_str_in(rules[i % rules.len()], a)));
        row.insert(String::from_str_in("message", a), V::Text(String::from_str_in(messages[i % messages.len()], a)));
        if i % 2 == 0 {
            row.insert(String::from_str_in("code", a), V::Text(String::from_str_in(codes[i % codes.len()], a)));
        }
        if i % 3 == 0 {
            row.insert(
                String::from_str_in("suggestion", a),
                V::Text(String::from_str_in(suggestions[i % suggestions.len()], a)),
            );
        }
        V::Map(row)
    });

    let doc = V::array_from(rows, a);
    let json_text = ok(blaze_json::to_string_in(&doc, blaze_json::WriteOptions::COMPACT, a));
    let tab_text = ok(write(&doc, a));

    // Verify lossless round-trip on the full 50-item sparse-schema diagnostic table!
    let tab_back = ok(read(tab_text.as_bytes(), Limits::SHIPPED, a));
    assert_eq!(tab_back, doc);
    assert!(tab_text.as_str().starts_with("[[code col file line message package rule severity suggestion];"));

    let json_len = json_text.len();
    let tab_len = tab_text.len();
    assert!(
        tab_len.widen_to::<u128>() * 100 <= json_len.widen_to::<u128>() * 60,
        "expected blaze-tab ({tab_len} B) to be >= 40% smaller than compact JSON ({json_len} B)"
    );
    // Pin exact byte counts (4,381 B vs 7,949 B = 44.9% smaller) to catch accidental format bloat.
    assert_eq!((tab_len, json_len), (4381, 7949));
}

#[test]
fn edge_cases_empty_table_quoted_headers_and_smallest_limits() {
    let a = heap();
    // Empty and comment-only documents are refused.
    assert_eq!(refuse(b"").what, What::End { expected: Expected::Value });
    assert_eq!(refuse(b"# only a comment\n   ").what, What::End { expected: Expected::Value });

    // Zero-row table parses as an empty list.
    assert_eq!(parse("[[a b];]"), V::empty_array(a));

    // Quoted column names (spaces, colons, reserved words) round-trip in tables.
    let v = V::array_from(
        [
            V::record(a).field("col one", &1).field("a:b", "x").field("null", &true).build(),
            V::record(a).field("col one", &2).field("a:b", "y").field("null", &false).build(),
        ],
        a,
    );
    let compact = round_trip(&v);
    assert_eq!(compact.as_str(), "[[\"a:b\" \"col one\" \"null\"];[x 1 true] [y 2 false]]");

    // Equivalent decoded headers and cells have one sorted spelling.
    let escaped = parse(r#"[[z "\u0061"]; ["\u005F" "x\"y"]]"#);
    assert_eq!(round_trip(&escaped).as_str(), r#"[[a z];["x\"y" "_"]]"#);

    // KeyOrder::Insertion preserves first-seen column order on sparse tables.
    let sparse = V::array_from(
        [
            V::record(a).field("z", &1).field("a", &2).build(),
            V::record(a).field("a", &3).field("m", &4).build(),
        ],
        a,
    );
    let ins = ok(write_with(&sparse, WriteOptions { keys: KeyOrder::Insertion, ..WriteOptions::COMPACT }, a));
    assert_eq!(ins.as_str(), "[[z a m];[1 2 _] [_ 3 4]]");
    assert_eq!(parse(ins.as_str()), sparse);

    // `-0` parses as Int(0); `-0.0` parses as Float(-0.0) with sign bit preserved.
    assert_eq!(parse("-0"), V::Int(Int::from_u64(0)));
    assert_eq!(parse("-0.0").as_f64().map(f64::to_bits), Some((-0.0f64).to_bits()));

    // Special floats inside tables round-trip losslessly.
    let floats = V::array_from(
        [
            V::record(a).field("k", "a").field("v", &f64::NAN).build(),
            V::record(a).field("k", "b").field("v", &f64::INFINITY).build(),
            V::record(a).field("k", "c").field("v", &f64::NEG_INFINITY).build(),
            V::record(a).field("k", "d").field("v", &-0.0f64).build(),
        ],
        a,
    );
    let floats_text = round_trip(&floats);
    assert_eq!(floats_text.as_str(), "[[k v];[a nan] [b inf] [c -inf] [d -0.0]]");

    // Limits::SMALLEST accepts a 1-byte scalar and refuses 2-byte inputs.
    assert_eq!(ok(read(b"7", Limits::SMALLEST, a)).as_u64(), Some(7));
    assert_eq!(
        failure(read(b"12", Limits::SMALLEST, a)).what,
        What::TooLarge { len: 2, most: 1 }
    );
}

#[test]
fn expanded_keys_have_one_budget_across_tables_and_skip_absences() {
    let input = b"[[[abcdefghijklmno];[1] [2]] [[abcdefghijklmno];[3] [4]]]";
    let limits = Limits { most_bytes: input.len(), ..Limits::SHIPPED };
    assert!(read(input, limits, heap()).is_ok());

    // Two tables exactly fill the 64 KiB expansion budget with present cells.
    for last in ["_", "1"] {
        let mut text = String::new_in(heap());
        text.push('[');
        for cell in ["_", last] {
            text.push_str(" [[");
            for _ in 0..256 {
                text.push('a');
            }
            text.push_str("];");
            for _ in 0..128 {
                text.push_str(" [1]");
            }
            text.push_str(" [");
            text.push_str(cell);
            text.push_str("]]");
        }
        text.push(']');
        for most_bytes in [text.len(), Limits::SHIPPED.most_bytes, usize::MAX] {
            let limits = Limits { most_bytes, ..Limits::SHIPPED };
            let result = read(text.as_bytes(), limits, heap());
            if last == "_" {
                assert!(result.is_ok());
            } else {
                assert_eq!(failure(result).what, What::TooLarge { len: 65_792, most: 65_536 });
            }
        }
    }
}

#[test]
fn long_repeated_columns_stay_readable_after_writing() {
    assert_eq!(Limits::copied_key_budget(8192), 131_072);
    assert_eq!(Limits::copied_key_budget(usize::MAX), 256 << 20);
    let rows = (0..257).map(|_| {
        let mut key = String::new_in(heap());
        for _ in 0..256 {
            key.push('a');
        }
        let mut map = Map::new_in(heap());
        map.insert(key, V::Null);
        V::Map(map)
    });
    let mut first = V::array_from(rows, heap());
    let text = round_trip(&first);
    assert!(text.as_str().starts_with("[{"));

    // Both tables fit alone. Together they exceed the shared budget by one key.
    let Some(list) = first.as_list_mut() else {
        panic!("expected a list");
    };
    let second = list.split_off(128);
    let text = round_trip(&V::array_from([first, V::List(second)], heap()));
    assert!(text.as_str().starts_with("[[["));
    assert!(text.as_str().contains("]] [{"));
}

#[test]
fn special_floats_respect_number_limit() {
    for token in ["inf", "nan", "-inf"] {
        let most = token.len() - 1;
        let limits = Limits { most_number_len: most, ..Limits::SHIPPED };
        let err = failure(read(token.as_bytes(), limits, heap()));
        assert_eq!(err.what, What::NumberTooLong { most });
    }
}

#[test]
fn empty_containers_consume_write_depth() {
    for text in ["[[]]", "[{}]", "{a:[]}"] {
        let options = WriteOptions { most_depth: 1, ..WriteOptions::COMPACT };
        let err = failure(write_with(&parse(text), options, heap()));
        assert_eq!(err.what, WriteWhat::TooDeep { most: 1 });
    }
}

#[test]
fn sparse_coverage_is_bounded_and_exact_at_integer_limits() {
    use crate::write::meets_coverage;
    assert!(meets_coverage(1, 101, 0));
    assert!(!meets_coverage(1, 101, 1));
    assert!(!meets_coverage(usize::MAX / 2, usize::MAX, 50));
    assert!(meets_coverage(usize::MAX / 2 + 1, usize::MAX, 50));
}

#[test]
fn malformed_unicode_reports_the_first_bad_scalar() {
    for text in [r#""中\u12é""#, r#""中\uD800\u12é""#] {
        let err = refuse(text.as_bytes());
        assert_eq!(Some(err.at), text.find('é'));
        assert_eq!(err.what, What::Unexpected { found: 'é', expected: Expected::HexDigit });
    }
    round_trip(&parse(r#"[["é\n😀"];["中\tβ"]]"#));
}

#[test]
fn table_dimensions_include_absent_fields_and_reject_overflow() {
    assert_eq!(Limits::table_cells(Limits::MOST_ROWS, 4), Ok(Limits::MOST_CELLS));
    assert_eq!(
        Limits::table_cells(Limits::MOST_ROWS + 1, 1),
        Err(What::TooMany { kind: "table rows", most: Limits::MOST_ROWS })
    );
    for (rows, cols) in [(Limits::MOST_ROWS, 5), (2, usize::MAX)] {
        assert_eq!(
            Limits::table_cells(rows, cols),
            Err(What::TooMany { kind: "table cells", most: Limits::MOST_CELLS })
        );
    }
}

#[test]
fn oversized_headers_are_refused_and_wide_maps_stay_maps() {
    let a = heap();
    let mut row = Map::new_in(a);
    let mut header = String::from_str_in("[[", a);
    for index in 0..Limits::MOST_COLUMNS {
        let key = blaze_own::text::format(a, core::format_args!("c{index}"));
        header.push_str(key.as_str());
        header.push(' ');
        row.insert(key, V::Null);
    }
    header.push_str("];]");
    assert!(read(header.as_bytes(), Limits::SHIPPED, a).is_ok());
    header.truncate(header.len() - 3);
    let at = header.len();
    header.push_str("extra];]");
    let error = refuse(header.as_bytes());
    assert_eq!(error.at, at);
    assert_eq!(error.what, What::TooMany { kind: "table columns", most: Limits::MOST_COLUMNS });

    row.insert(String::from_str_in("extra", a), V::Null);
    let value = V::array_from([V::Map(row)], a);
    let text = ok(write(&value, a));
    assert!(text.as_str().starts_with("[{"));
    assert_eq!(parse(text.as_str()), value);
}

#[test]
fn controls_cannot_hide_in_comments_strings_or_continuations() {
    for bad in [
        "1 #\0ignored", "#bad\u{1f}\n1", "1 #bad\r2", "[1\r2]", "0x[ab\rcd]",
        "\"a\u{7f}\"", "\"\"\"a\rb\"\"\"", "\"a\\\r\n\rb\"", "[[\"a\0\"];[1]]",
    ] {
        assert!(read(bad.as_bytes(), Limits::SHIPPED, heap()).is_err(), "{bad:?}");
    }
    let err = refuse(b"1 #\r\n#\xff");
    assert_eq!((err.what, err.at, err.line, err.col), (What::Utf8, 6, 2, 2));
    let value = parse("# valid\r\n[[a b];\r\n[\"x\\\r\n y\" 0x[ab\r\ncd]]]");
    assert_eq!(value, parse("[[a b];[xy 0x[abcd]]]"));
    let escaped = parse(r#""\0\u{7f}\r\n""#);
    assert_eq!(round_trip(&escaped).as_str(), r#""\0\u{7f}\r\n""#);
}

#[test]
fn number_budget_stops_before_malformed_tail() {
    let limits = Limits { most_number_len: 4, ..Limits::SHIPPED };
    for number in ["12345_", "-1.23_", "1e+23_"] {
        let err = failure(read(number.as_bytes(), limits, heap()));
        assert_eq!((err.at, err.what), (0, What::NumberTooLong { most: 4 }));
    }
    assert!(read(b"1e+2", limits, heap()).is_ok());
}

#[test]
fn unfinished_table_releases_parser_storage() {
    let counting = blaze_own::testing::Counting::new(heap());
    let owner = blaze_own::Erased::new(&counting);
    assert!(read(b"{items: [[sku qty]; [A1", Limits::SHIPPED, owner.handle()).is_err());
    assert!(counting.allocations() > 0);
    counting.check().unwrap();
}
