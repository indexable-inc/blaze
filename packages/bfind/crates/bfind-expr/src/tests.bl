//! Comprehensive unit tests for `bfind-expr`:
//! - All boolean operators (`!`, `-`, `NOT`, `AND`, implicit AND, `OR`, `|`, parentheses)
//! - Quoted exact & sloppy phrases (`"instagram story"`, `"instagram story"~5`, `NEAR/3`, chained `NEAR`)
//! - Range filters (`size:>1mb`, `size:10kb..2mb`, `size:<500b`, `mtime:<7d`, `mtime:<24h`, `mtime:>30d`,
//!   `depth:<=3`, `depth:1..4`, `duration:>30s`, `duration:10s..2m`, `res:>=1080p`, `res:4k`,
//!   `width:>=1920`, `height:>=1080`, `pages:>5`, `pages:1..20`)
//! - Field prefixes (Path/FS, Code AST/Symbols, Media/PDF) & `FileKind` validation
//! - Fuzzy terms (`~fuzzy`, `fuzzy~`, `fuzzy~2`), regex literals (`/post.*story/i`, escaped `\/`), boosts (`story^3`, `(a OR b)^2.5`)
//! - `similar:frame.png` & quoted `similar:"my frame.png"`
//! - LLM-first `blaze-tab` and `blaze-json` strict schema decoding, unknown-key refusal with typo hints, and `QueryHints`
//! - `explain_ast` formatting & deterministic BLAKE3 fingerprints
//! - Recursion depth-limit refusal (`ParseError::TooDeep`) & exact byte-offset error reporting
//! - Sans-IO `eval_bool_expr` evaluation & `extract_positive_terms` (De Morgan polarity, trigrams, bounded DNF)

use blaze_own::{FixedString, SharedAlloc, testing};

use crate::{
    BoostWeights, DEFAULT_FUZZY_DIST, FieldKind, FileKind, LeafPred, MAX_DNF_CLAUSES,
    MAX_PARSE_DEPTH, NumRange, ParseError, QueryExpr, RangeFilter, SchemaError, TimeRange,
    eval_bool_expr, explain_ast, extract_positive_terms, parse_query_json, parse_query_str,
    parse_query_tab,
};

#[track_caller]
fn must_ok<T, E: core::fmt::Debug>(r: Result<T, E>, msg: &str) -> T {
    match r {
        Ok(v) => v,
        Err(e) => panic!("{msg}: {e:?}"),
    }
}

#[track_caller]
fn must_some<T>(o: Option<T>, msg: &str) -> T {
    match o {
        Some(v) => v,
        None => panic!("{msg}"),
    }
}

#[track_caller]
fn must_err<T: core::fmt::Debug, E>(r: Result<T, E>, msg: &str) -> E {
    match r {
        Err(e) => e,
        Ok(v) => panic!("{msg}: got Ok({v:?})"),
    }
}

fn test_alloc() -> SharedAlloc<'static> {
    testing::heap().shared()
}

#[test]
fn human_implicit_and_and_ergonomics() {
    let alloc = test_alloc();
    let expr = must_ok(parse_query_str("insta story", alloc), "parse implicit AND");
    let explained = must_ok(explain_ast(&expr, alloc), "explain");
    assert_eq!(explained.as_str(), "(AND insta story)");

    // Rarest byte anchor for "story": 'y' (rarity 220) is at index 4!
    match &expr {
        QueryExpr::And(items) => {
            assert_eq!(items.len(), 2);
            match &items[1] {
                QueryExpr::Term { raw, lower, anchor_idx, anchor_lo, anchor_hi, fuzzy_max_dist, boost } => {
                    assert_eq!(raw.as_str(), "story");
                    assert_eq!(lower.as_str(), "story");
                    assert_eq!(*anchor_idx, 4);
                    assert_eq!(*anchor_lo, b'y');
                    assert_eq!(*anchor_hi, b'Y');
                    assert_eq!(*fuzzy_max_dist, 0);
                    assert!((*boost - 1.0).abs() < 1e-6);
                }
                other => panic!("expected Term, got {other:?}"),
            }
        }
        other => panic!("expected And, got {other:?}"),
    }
}

#[test]
fn boolean_precedence_or_pipe_and_not() {
    let alloc = test_alloc();

    // Tight pipe OR
    let e1 = must_ok(parse_query_str("insta|story", alloc), "tight pipe OR");
    assert_eq!(must_ok(explain_ast(&e1, alloc), "explain").as_str(), "(OR insta story)");

    // Full boolean precedence: OR < AND < NOT < parens
    let e2 = must_ok(parse_query_str("(insta OR instagram) AND story !install", alloc), "complex boolean");
    assert_eq!(
        must_ok(explain_ast(&e2, alloc), "explain").as_str(),
        "(AND (OR insta instagram) story (NOT install))"
    );

    // `-` and `!` and `NOT` are all equivalent negations
    let neg_bang = must_ok(parse_query_str("!install", alloc), "!install");
    let neg_dash = must_ok(parse_query_str("-install", alloc), "-install");
    let neg_word = must_ok(parse_query_str("NOT install", alloc), "NOT install");
    assert_eq!(must_ok(explain_ast(&neg_bang, alloc), "explain"), must_ok(explain_ast(&neg_dash, alloc), "explain"));
    assert_eq!(must_ok(explain_ast(&neg_dash, alloc), "explain"), must_ok(explain_ast(&neg_word, alloc), "explain"));
    assert_eq!(must_ok(explain_ast(&neg_bang, alloc), "explain").as_str(), "(NOT install)");

    // AND binds tighter than OR: `a b OR c d` == `(a AND b) OR (c AND d)`
    let e3 = must_ok(parse_query_str("a b OR c d", alloc), "AND tighter than OR");
    assert_eq!(must_ok(explain_ast(&e3, alloc), "explain").as_str(), "(OR (AND a b) (AND c d))");

    // Hyphenated identifiers & Rust `::` paths stay intact as single terms
    let e4 = must_ok(parse_query_str("insta-story std::io::Error println!", alloc), "identifiers");
    assert_eq!(
        must_ok(explain_ast(&e4, alloc), "explain").as_str(),
        "(AND insta-story std::io::Error println!)"
    );
}

#[test]
fn quoted_phrases_slop_and_near() {
    let alloc = test_alloc();

    let mixed = must_ok(parse_query_str(r#"Start NEAR "Foo Bar" NEAR End"#, alloc), "mixed NEAR");
    let copied = must_ok(mixed.try_clone_in(alloc), "clone mixed NEAR");
    assert!(matches!(
        &copied,
        QueryExpr::Phrase { raw, raw_lower, .. }
            if raw.as_str() == "Start Foo Bar End" && raw_lower.as_str() == "start foo bar end"
    ));
    assert_eq!(
        must_ok(explain_ast(&copied, alloc), "mixed explanation").as_str(),
        r#""Start Foo Bar End"~5"#
    );
    let folded = must_ok(parse_query_str(r#""start foo bar end"~5"#, alloc), "folded phrase");
    assert_ne!(
        must_ok(copied.fingerprint(alloc), "mixed fingerprint"),
        must_ok(folded.fingerprint(alloc), "folded fingerprint")
    );

    let exact = must_ok(parse_query_str(r#""instagram story""#, alloc), "exact phrase");
    match &exact {
        QueryExpr::Phrase { words, raw_lower, max_slop, boost, .. } => {
            assert_eq!(words.len(), 2);
            assert_eq!(words[0].as_str(), "instagram");
            assert_eq!(words[1].as_str(), "story");
            assert_eq!(raw_lower.as_str(), "instagram story");
            assert_eq!(*max_slop, 0);
            assert!((*boost - 1.0).abs() < 1e-6);
        }
        other => panic!("expected Phrase, got {other:?}"),
    }

    let sloppy = must_ok(parse_query_str(r#""instagram story"~5"#, alloc), "sloppy phrase");
    match &sloppy {
        QueryExpr::Phrase { words, raw_lower, max_slop, boost, .. } => {
            assert_eq!(words.len(), 2);
            assert_eq!(raw_lower.as_str(), "instagram story");
            assert_eq!(*max_slop, 5);
            assert!((*boost - 1.0).abs() < 1e-6);
        }
        other => panic!("expected Phrase, got {other:?}"),
    }
    assert_eq!(must_ok(explain_ast(&sloppy, alloc), "explain").as_str(), r#""instagram story"~5"#);

    let boosted_sloppy = must_ok(parse_query_str(r#""instagram story"~5^2.5"#, alloc), "sloppy boosted");
    match &boosted_sloppy {
        QueryExpr::Phrase { max_slop, boost, .. } => {
            assert_eq!(*max_slop, 5);
            assert!((*boost - 2.5).abs() < 1e-6);
        }
        other => panic!("expected Phrase, got {other:?}"),
    }

    // NEAR/N operator
    let near = must_ok(parse_query_str("instagram NEAR/3 story", alloc), "NEAR/3");
    match &near {
        QueryExpr::Phrase { words, raw_lower, max_slop, .. } => {
            assert_eq!(words.len(), 2);
            assert_eq!(words[0].as_str(), "instagram");
            assert_eq!(words[1].as_str(), "story");
            assert_eq!(raw_lower.as_str(), "instagram story");
            assert_eq!(*max_slop, 3);
        }
        other => panic!("expected Phrase from NEAR/3, got {other:?}"),
    }

    // Chained NEAR + boolean operators
    let chained = must_ok(parse_query_str("post NEAR/2 instagram NEAR/5 story !draft", alloc), "chained NEAR");
    assert_eq!(
        must_ok(explain_ast(&chained, alloc), "explain").as_str(),
        r#"(AND "post instagram story"~5 (NOT draft))"#
    );
}

#[test]
fn fuzzy_regex_and_boost_operators() {
    let alloc = test_alloc();

    // Prefix `~fuzzy`, suffix `fuzzy~`, explicit distance `fuzzy~2`
    let f1 = must_ok(parse_query_str("~fuzzy", alloc), "~fuzzy");
    match &f1 {
        QueryExpr::Term { lower, fuzzy_max_dist, boost, .. } => {
            assert_eq!(lower.as_str(), "fuzzy");
            assert_eq!(*fuzzy_max_dist, DEFAULT_FUZZY_DIST);
            assert!((*boost - 1.0).abs() < 1e-6);
        }
        other => panic!("expected fuzzy Term, got {other:?}"),
    }

    let f2 = must_ok(parse_query_str("instagram~2^3", alloc), "fuzzy + boost");
    match &f2 {
        QueryExpr::Term { lower, fuzzy_max_dist, boost, .. } => {
            assert_eq!(lower.as_str(), "instagram");
            assert_eq!(*fuzzy_max_dist, 2);
            assert!((*boost - 3.0).abs() < 1e-6);
        }
        other => panic!("expected Term, got {other:?}"),
    }
    assert_eq!(must_ok(explain_ast(&f2, alloc), "explain").as_str(), "instagram~2^3");

    // Boost alone (`story^3`) and grouped boost (`(insta OR story)^2.5`)
    let b1 = must_ok(parse_query_str("story^3", alloc), "story^3");
    assert_eq!(must_ok(explain_ast(&b1, alloc), "explain").as_str(), "story^3");

    let b2 = must_ok(parse_query_str("(insta OR story)^2.5", alloc), "grouped boost");
    assert_eq!(must_ok(explain_ast(&b2, alloc), "explain").as_str(), "(OR insta^2.5 story^2.5)");

    // Regex literal `/post.*story/i` and escaped slash `/foo\/bar/`
    let r1 = must_ok(parse_query_str("/post.*story/i", alloc), "regex /i");
    match &r1 {
        QueryExpr::Regex { pattern, case_insensitive } => {
            assert_eq!(pattern.as_str(), "post.*story");
            assert!(*case_insensitive);
        }
        other => panic!("expected Regex, got {other:?}"),
    }
    assert_eq!(must_ok(explain_ast(&r1, alloc), "explain").as_str(), "/post.*story/i");

    let r2 = must_ok(parse_query_str(r"/foo\/bar/", alloc), "escaped slash regex");
    match &r2 {
        QueryExpr::Regex { pattern, case_insensitive } => {
            assert_eq!(pattern.as_str(), "foo/bar");
            assert!(!*case_insensitive);
        }
        other => panic!("expected Regex, got {other:?}"),
    }
    assert_eq!(must_ok(explain_ast(&r2, alloc), "explain").as_str(), r"/foo\/bar/");
}

#[test]
fn all_field_prefixes_and_file_kinds() {
    let alloc = test_alloc();

    let cases: &[(&str, FieldKind)] = &[
        ("name:readme", FieldKind::Name),
        ("dir:crates", FieldKind::Dir),
        ("path:bfind", FieldKind::Path),
        ("in:bfind", FieldKind::Path),
        ("ext:rs", FieldKind::Ext),
        ("lang:rust", FieldKind::Lang),
        ("kind:video", FieldKind::Kind),
        ("type:dir", FieldKind::Kind),
        ("sym:QueryExpr", FieldKind::Sym),
        ("fn:walk", FieldKind::Fn),
        ("struct:Parser", FieldKind::Struct),
        ("enum:FieldKind", FieldKind::Enum),
        ("trait:Allocator", FieldKind::Trait),
        ("impl:Display", FieldKind::Impl),
        ("import:blaze_own", FieldKind::Import),
        ("def:parse_query_str", FieldKind::Def),
        ("title:roadmap", FieldKind::Title),
        ("author:andrew", FieldKind::Author),
        ("codec:h265", FieldKind::Codec),
        ("transcript:launch", FieldKind::Transcript),
    ];

    for &(input, expected_field) in cases {
        let expr = must_ok(parse_query_str(input, alloc), input);
        match &expr {
            QueryExpr::Field { field, .. } => assert_eq!(*field, expected_field, "for {input}"),
            other => panic!("expected Field for {input}, got {other:?}"),
        }
    }

    // FileKind parsing & normalization
    let kv = must_ok(parse_query_str("kind:video", alloc), "kind:video");
    assert_eq!(kv.as_file_kind(), Some(FileKind::Video));

    let kd = must_ok(parse_query_str("type:folder", alloc), "type:folder");
    assert_eq!(kd.as_file_kind(), Some(FileKind::Dir));
    assert_eq!(must_ok(explain_ast(&kd, alloc), "explain").as_str(), "kind:dir");

    // CSV and grouped field values
    let multi_ext = must_ok(parse_query_str("ext:.rs,ts,mjs", alloc), "csv ext");
    assert_eq!(must_ok(explain_ast(&multi_ext, alloc), "explain").as_str(), "ext:(OR rs ts mjs)");

    let grouped_fn = must_ok(parse_query_str("fn:(walk OR scan)", alloc), "grouped fn");
    assert_eq!(must_ok(explain_ast(&grouped_fn, alloc), "explain").as_str(), "fn:(OR walk scan)");

    // Invalid FileKind is loudly rejected with exact offset
    let bad_kind = must_err(parse_query_str("kind:spreadsheet", alloc), "reject unknown kind");
    assert_eq!(bad_kind, ParseError::InvalidFileKind { offset: 5 });

    // `similar:` unquoted and quoted
    let sim1 = must_ok(parse_query_str("similar:frame.png", alloc), "similar");
    match &sim1 {
        QueryExpr::SimilarTo { path } => assert_eq!(path.as_str(), "frame.png"),
        other => panic!("expected SimilarTo, got {other:?}"),
    }
    let sim2 = must_ok(parse_query_str(r#"similar:"clip 01/frame.png""#, alloc), "quoted similar");
    match &sim2 {
        QueryExpr::SimilarTo { path } => assert_eq!(path.as_str(), "clip 01/frame.png"),
        other => panic!("expected SimilarTo, got {other:?}"),
    }
}

#[test]
fn range_filters_all_units_and_bounds() {
    let alloc = test_alloc();

    // Size ranges
    assert_eq!(
        must_ok(parse_query_str("size:>1mb", alloc), "parse range"),
        QueryExpr::Range(RangeFilter::Size(NumRange::gt(1024 * 1024)))
    );
    assert_eq!(
        must_ok(parse_query_str("size:10kb..2mb", alloc), "parse range"),
        QueryExpr::Range(RangeFilter::Size(NumRange::between(10 * 1024, 2 * 1024 * 1024)))
    );
    assert_eq!(
        must_ok(parse_query_str("size:<500b", alloc), "parse range"),
        QueryExpr::Range(RangeFilter::Size(NumRange::lt(500)))
    );
    assert_eq!(
        must_ok(parse_query_str("size:>=1.5mb", alloc), "parse range"),
        QueryExpr::Range(RangeFilter::Size(NumRange::gte(1_572_864)))
    );

    // Mtime ranges
    assert_eq!(
        must_ok(parse_query_str("mtime:<7d", alloc), "parse range"),
        QueryExpr::Range(RangeFilter::Mtime(TimeRange::from_age_secs(NumRange::lt(7 * 86_400))))
    );
    assert_eq!(
        must_ok(parse_query_str("mtime:<24h", alloc), "parse range"),
        QueryExpr::Range(RangeFilter::Mtime(TimeRange::from_age_secs(NumRange::lt(24 * 3600))))
    );
    assert_eq!(
        must_ok(parse_query_str("mtime:>30d", alloc), "parse range"),
        QueryExpr::Range(RangeFilter::Mtime(TimeRange::from_age_secs(NumRange::gt(30 * 86_400))))
    );
    let recent = TimeRange::from_age_secs(NumRange::lt(7 * 86_400));
    assert!(recent.matches_timestamp(1_000_000 - 3600, 1_000_000));
    assert!(!recent.matches_timestamp(1_000_000 - 10 * 86_400, 1_000_000));

    // Depth ranges
    assert_eq!(
        must_ok(parse_query_str("depth:<=3", alloc), "parse range"),
        QueryExpr::Range(RangeFilter::Depth(NumRange::lte(3)))
    );
    assert_eq!(
        must_ok(parse_query_str("depth:1..4", alloc), "parse range"),
        QueryExpr::Range(RangeFilter::Depth(NumRange::between(1, 4)))
    );

    // Duration ranges (units + MM:SS)
    assert_eq!(
        must_ok(parse_query_str("duration:>30s", alloc), "parse range"),
        QueryExpr::Range(RangeFilter::Duration(NumRange::gt(30)))
    );
    assert_eq!(
        must_ok(parse_query_str("duration:10s..2m", alloc), "parse range"),
        QueryExpr::Range(RangeFilter::Duration(NumRange::between(10, 120)))
    );
    assert_eq!(
        must_ok(parse_query_str("duration:1:30..5:00", alloc), "parse range"),
        QueryExpr::Range(RangeFilter::Duration(NumRange::between(90, 300)))
    );

    // Resolution, width, height, pages
    assert_eq!(
        must_ok(parse_query_str("res:>=1080p", alloc), "parse range"),
        QueryExpr::Range(RangeFilter::Resolution(NumRange::gte(1080)))
    );
    assert_eq!(
        must_ok(parse_query_str("res:4k", alloc), "parse range"),
        QueryExpr::Range(RangeFilter::Resolution(NumRange::exact(2160)))
    );
    assert_eq!(
        must_ok(parse_query_str("width:>=1920", alloc), "parse range"),
        QueryExpr::Range(RangeFilter::Width(NumRange::gte(1920)))
    );
    assert_eq!(
        must_ok(parse_query_str("height:>=1080", alloc), "parse range"),
        QueryExpr::Range(RangeFilter::Height(NumRange::gte(1080)))
    );
    assert_eq!(
        must_ok(parse_query_str("pages:>5", alloc), "parse range"),
        QueryExpr::Range(RangeFilter::Pages(NumRange::gt(5)))
    );
    assert_eq!(
        must_ok(parse_query_str("pages:1..20", alloc), "parse range"),
        QueryExpr::Range(RangeFilter::Pages(NumRange::between(1, 20)))
    );

    // Reversed range is refused loudly
    let err = must_err(parse_query_str("pages:20..5", alloc), "reject reversed page range");
    assert!(matches!(err, ParseError::InvalidRange { offset: 6, field: "pages", .. }));
}

#[test]
fn llm_schema_tab_and_json_produce_identical_ast_and_hints() {
    let alloc = test_alloc();

    let tab_input = br#"{
        must: ["instagram" "fn:walk"]
        should: ["story^3" "reel"]
        must_not: ["install"]
        phrases: ["\"instagram story\"~5"]
        kind: [video image]
        ext: [mp4 mov]
        sym: [upload_story]
        size: ">1mb"
        mtime: "<7d"
        duration: "10s..2m"
        res: ">=1080p"
        similar: "frame.png"
        boost: { dir: 3.0 sym: 2.5 }
    }"#;

    let json_input = br#"{
        "must": ["instagram", "fn:walk"],
        "should": ["story^3", "reel"],
        "must_not": ["install"],
        "phrases": ["\"instagram story\"~5"],
        "kind": ["video", "image"],
        "ext": ["mp4", "mov"],
        "sym": ["upload_story"],
        "size": ">1mb",
        "mtime": "<7d",
        "duration": "10s..2m",
        "res": ">=1080p",
        "similar": "frame.png",
        "boost": { "dir": 3.0, "sym": 2.5 }
    }"#;

    let from_tab = must_ok(parse_query_tab(tab_input, alloc), "parse blaze-tab schema");
    let from_json = must_ok(parse_query_json(json_input, alloc), "parse blaze-json schema");

    assert_eq!(from_tab, from_json);
    assert!((from_tab.hints.boost.dir - 3.0).abs() < 1e-6);
    assert!((from_tab.hints.boost.sym - 2.5).abs() < 1e-6);
    assert!((from_tab.hints.boost.name - BoostWeights::DEFAULT.name).abs() < 1e-6);

    // Deterministic BLAKE3 fingerprint matches between TAB and JSON decodes!
    assert_eq!(must_ok(from_tab.expr.fingerprint(alloc), "fingerprint"), must_ok(from_json.expr.fingerprint(alloc), "fingerprint"));

    let explained = must_ok(explain_ast(&from_tab.expr, alloc), "explain");
    assert_eq!(
        explained.as_str(),
        r#"(AND instagram fn:walk (OR story^3 reel) (NOT install) "instagram story"~5 kind:(OR video image) ext:(OR mp4 mov) sym:upload_story size:>1048576B mtime:<604800s duration:10s..120s res:>=1080p similar:"frame.png")"#
    );

    // Strict schema refuses unknown keys with typo suggestions!
    let bad_tab = br#"{ must: ["story"] knd: ["video"] }"#;
    let err = must_err(parse_query_tab(bad_tab, alloc), "reject invalid tab");
    match err {
        SchemaError::Shape(se) => {
            assert!(se.note.as_str().contains("knd"), "note: {}", se.note.as_str());
            assert!(se.note.as_str().contains("kind"), "expected typo hint for 'kind', got: {}", se.note.as_str());
        }
        other => panic!("expected Shape error for unknown key, got {other:?}"),
    }

    // Empty structured query refused
    assert!(matches!(parse_query_json(b"{}", alloc), Err(SchemaError::EmptyQuery)));

    // Structured phrase map & regex map in JSON
    let rich_json = br#"{
        "phrases": [{ "text": "post an instagram story", "slop": 4, "boost": 2.0 }],
        "regex": [{ "pattern": "post.*story", "case_insensitive": true }],
        "case_sensitive": true
    }"#;
    let rich = must_ok(parse_query_json(rich_json, alloc), "rich json");
    assert!(rich.hints.case_sensitive);
    assert_eq!(
        must_ok(explain_ast(&rich.expr, alloc), "explain").as_str(),
        r#"(AND "post an instagram story"~4^2 /post.*story/i)"#
    );
}

#[test]
fn depth_limit_and_byte_offset_errors() {
    let alloc = test_alloc();

    // Exactly MAX_PARSE_DEPTH nested parens succeeds; MAX_PARSE_DEPTH + 1 fails with TooDeep!
    let mut ok_input = FixedString::<{ 2 * (MAX_PARSE_DEPTH + 1) + 5 }>::new();
    for _ in 0..MAX_PARSE_DEPTH {
        assert!(ok_input.try_push('(').is_ok());
    }
    assert!(ok_input.try_push_str("story").is_ok());
    for _ in 0..MAX_PARSE_DEPTH {
        assert!(ok_input.try_push(')').is_ok());
    }
    let ok_expr = must_ok(parse_query_str(ok_input.as_str(), alloc), "depth == MAX_PARSE_DEPTH");
    assert_eq!(must_ok(explain_ast(&ok_expr, alloc), "explain").as_str(), "story");

    let mut deep_input = FixedString::<{ 2 * (MAX_PARSE_DEPTH + 1) + 5 }>::new();
    for _ in 0..=MAX_PARSE_DEPTH {
        assert!(deep_input.try_push('(').is_ok());
    }
    assert!(deep_input.try_push_str("story").is_ok());
    for _ in 0..=MAX_PARSE_DEPTH {
        assert!(deep_input.try_push(')').is_ok());
    }
    let err = must_err(parse_query_str(deep_input.as_str(), alloc), "reject excessive depth");
    assert_eq!(
        err,
        ParseError::TooDeep { offset: MAX_PARSE_DEPTH, max_depth: MAX_PARSE_DEPTH }
    );

    // Unary negation recursion also respects MAX_PARSE_DEPTH
    let mut deep_not = FixedString::<{ 2 * (MAX_PARSE_DEPTH + 1) + 5 }>::new();
    for _ in 0..=MAX_PARSE_DEPTH {
        assert!(deep_not.try_push('!').is_ok());
    }
    assert!(deep_not.try_push_str("x").is_ok());
    assert!(matches!(
        parse_query_str(deep_not.as_str(), alloc),
        Err(ParseError::TooDeep { max_depth: MAX_PARSE_DEPTH, .. })
    ));

    // Exact byte-offset diagnostics
    assert_eq!(parse_query_str("   ", alloc), Err(ParseError::EmptyQuery));
    assert_eq!(
        parse_query_str("a (b OR c", alloc),
        Err(ParseError::UnclosedParen { open_offset: 2 })
    );
    assert_eq!(
        parse_query_str("a b)", alloc),
        Err(ParseError::UnexpectedCloseParen { offset: 3 })
    );
    assert_eq!(
        parse_query_str(r#"foo "unterminated"#, alloc),
        Err(ParseError::UnterminatedQuote { start_offset: 4 })
    );
    assert_eq!(
        parse_query_str("foo /abc/z", alloc),
        Err(ParseError::InvalidRegexFlag { offset: 9, flag: 'z' })
    );
    assert_eq!(
        parse_query_str("story^0", alloc),
        Err(ParseError::InvalidBoost { offset: 6 })
    );
}

#[test]
fn query_byte_token_and_node_budgets_are_independent() {
    use crate::parser::{MAX_EXPR_NODES, MAX_QUERY_BYTES, MAX_QUERY_TOKENS};

    let alloc = test_alloc();
    let bytes = [b' '; MAX_QUERY_BYTES + 1];
    let text = must_ok(core::str::from_utf8(&bytes), "ASCII spaces");
    assert!(matches!(
        parse_query_str(text, alloc),
        Err(ParseError::Limit { resource: "query bytes", max: MAX_QUERY_BYTES, .. })
    ));

    // Parentheses count as tokens even though they collapse out of the AST.
    let mut tokens = FixedString::<{ 2 * MAX_QUERY_TOKENS }>::new();
    for _ in 0..=MAX_QUERY_TOKENS / 9 {
        assert!(tokens.try_push_str("((((x)))) ").is_ok());
    }
    assert!(matches!(
        parse_query_str(tokens.as_str(), alloc),
        Err(ParseError::Limit { resource: "tokens", max: MAX_QUERY_TOKENS, .. })
    ));

    let mut nodes = FixedString::<{ 2 * MAX_EXPR_NODES }>::new();
    for _ in 0..MAX_EXPR_NODES {
        assert!(nodes.try_push_str("x ").is_ok());
    }
    // The AND node itself also consumes a slot.
    assert!(matches!(
        parse_query_str(nodes.as_str(), alloc),
        Err(ParseError::Limit { resource: "expression nodes", max: MAX_EXPR_NODES, .. })
    ));
}

#[test]
fn manually_nested_ast_is_checked_before_visiting_leaves() {
    use crate::explain::ExplainError;

    let alloc = test_alloc();
    let mut expr = must_ok(parse_query_str("leaf", alloc), "term");
    for _ in 0..=MAX_PARSE_DEPTH {
        let inner = must_ok(blaze_own::Box::try_new_in(expr, alloc).map_err(|err| err.why), "box");
        expr = QueryExpr::Not(inner);
    }
    let visited = core::cell::Cell::new(false);
    let result = eval_bool_expr(&expr, |_| {
        visited.set(true);
        true
    });
    assert!(matches!(result, Err(ParseError::TooDeep { .. })));
    assert!(!visited.get());
    assert!(matches!(extract_positive_terms(&expr, alloc), Err(ParseError::TooDeep { .. })));
    assert!(matches!(expr.try_clone_in(alloc), Err(ParseError::TooDeep { .. })));
    assert!(matches!(expr.scale_boost(2.0), Err(ParseError::TooDeep { .. })));
    assert!(matches!(
        explain_ast(&expr, alloc),
        Err(ExplainError::Limit(ParseError::TooDeep { .. }))
    ));
    assert!(matches!(
        expr.fingerprint(alloc),
        Err(ExplainError::Limit(ParseError::TooDeep { .. }))
    ));
}

#[test]
fn dnf_product_accepts_limit_and_refuses_next_factor() {
    let alloc = test_alloc();
    let expr = must_ok(parse_query_str("(a|b) (c|d) (e|f) (g|h) (i|j) (k|l)", alloc), "64 clauses");
    let terms = must_ok(extract_positive_terms(&expr, alloc), "bounded product");
    assert_eq!(terms.dnf_clauses.len(), MAX_DNF_CLAUSES);
    // The negated product has just seven clauses, even with a group boost.
    let negated = must_ok(parse_query_str(
        "!((a|b) (c|d) (e|f) (g|h) (i|j) (k|l) (m|n))^2", alloc,
    ), "boost preserves polarity");
    assert_eq!(must_ok(extract_positive_terms(&negated, alloc), "negated product").dnf_clauses.len(), 7);
    for input in [
        "(a|b) (c|d) (e|f) (g|h) (i|j) (k|l) (m|n)",
        "!(!a !b | !c !d | !e !f | !g !h | !i !j | !k !l | !m !n)",
    ] {
        assert!(matches!(
            parse_query_str(input, alloc),
            Err(ParseError::Limit { resource: "DNF clauses", max: MAX_DNF_CLAUSES, .. })
        ), "{input}");
    }
}

#[test]
fn malformed_ranges_and_nonfinite_boost_products_are_rejected() {
    let alloc = test_alloc();
    assert_eq!(crate::parse_size_bytes("18446744073709551615b"), Some(u64::MAX));
    assert_eq!(crate::parse_seconds_atom("1:59:59", false), Some(7199));
    for input in [
        "size:18446744073709551616b",
        "size:1..=",
        "duration:1:60",
        "duration:1:60:00",
        "duration:18446744073709551615:00:00",
        "pages:4294967296",
        "width:10..界",
    ] {
        assert!(matches!(parse_query_str(input, alloc), Err(ParseError::InvalidRange { .. })), "{input}");
    }
    assert!(matches!(
        parse_query_str("x^1e30 NEAR y^1e30", alloc),
        Err(ParseError::InvalidBoost { .. })
    ));
    assert!(matches!(
        parse_query_str("(x^1e30)^1e30", alloc),
        Err(ParseError::InvalidBoost { .. })
    ));
}

#[test]
fn nul_and_invalid_utf8_are_rejected_at_query_boundaries() {
    let alloc = test_alloc();
    let direct = must_ok(QueryExpr::try_term("a\0b", 0, 1.0, alloc), "term storage");
    assert!(matches!(crate::ValidatedExpr::new(direct), Err(ParseError::Nul { .. })));
    assert_eq!(
        parse_query_str("界\0β", alloc),
        Err(ParseError::Nul { offset: "界".len() })
    );
    assert!(matches!(
        parse_query_json(br#"{"must":["a\u0000b"]}"#, alloc),
        Err(SchemaError::Nul)
    ));
    assert!(parse_query_json(b"{\"must\":[\"\xff\"]}", alloc).is_err());
    assert!(parse_query_tab(b"{must:[\"\xff\"]}", alloc).is_err());
}

#[test]
fn schema_counts_predicates_copied_to_each_branch() {
    let mut json = FixedString::<2048>::new();
    assert!(json.try_push_str(r#"{"must":[""#).is_ok());
    for _ in 0..512 {
        assert!(json.try_push_str("x ").is_ok());
    }
    assert!(json.try_push_str(
        r#""],"branches":[{"terms":"a"},{"terms":"b"},{"terms":"c"}]}"#
    ).is_ok());
    assert!(matches!(
        parse_query_json(json.as_str().as_bytes(), test_alloc()),
        Err(SchemaError::Limit { resource: "branch expression nodes", .. })
    ));
}

#[test]
fn eval_bool_expr_and_field_propagation() {
    let alloc = test_alloc();

    let expr = must_ok(parse_query_str(
        "(insta OR instagram) AND fn:(walk OR scan) AND size:>1mb AND kind:video !install",
        alloc,
    ), "parse eval query");

    struct Doc<'a> {
        text: &'a str,
        fns: &'a [&'a str],
        size: u64,
        kind: FileKind,
    }

    let eval_doc = |doc: &Doc<'_>| {
        must_ok(eval_bool_expr(&expr, |leaf| match leaf {
            LeafPred::Term { field: None, lower, .. } => doc.text.contains(lower),
            LeafPred::Term { field: Some(FieldKind::Fn), lower, .. } => {
                doc.fns.iter().any(|f| *f == *lower)
            }
            LeafPred::Term { field: Some(FieldKind::Kind), .. } => {
                leaf.as_file_kind() == Some(doc.kind)
            }
            LeafPred::Range(RangeFilter::Size(r)) => r.matches(doc.size),
            LeafPred::Term { .. } | LeafPred::Phrase { .. } | LeafPred::Regex { .. }
            | LeafPred::Range(_) | LeafPred::SimilarTo { .. } => false,
        }), "validated expression")
    };

    let good = Doc {
        text: "upload instagram reel",
        fns: &["scan", "render"],
        size: 2 * 1024 * 1024,
        kind: FileKind::Video,
    };
    assert!(eval_doc(&good));

    let excluded_install = Doc { text: "instagram install guide", ..good };
    assert!(!eval_doc(&excluded_install));

    let too_small = Doc { size: 512, ..good };
    assert!(!eval_doc(&too_small));

    let wrong_kind = Doc { kind: FileKind::Image, ..good };
    assert!(!eval_doc(&wrong_kind));

    let wrong_fn = Doc { fns: &["parse"], ..good };
    assert!(!eval_doc(&wrong_fn));
}

#[test]
fn extract_positive_terms_trigrams_demorgan_and_bounded_dnf() {
    let alloc = test_alloc();

    let expr = must_ok(parse_query_str(
        r#"(insta OR instagram) AND "post story"~5 AND ~fuzzy !install"#,
        alloc,
    ), "parse for extraction");

    let extracted = must_ok(extract_positive_terms(&expr, alloc), "positive terms");

    // Positive literals include insta, instagram, post, story, fuzzy — NEVER install!
    assert!(extracted.literals.iter().map(|l| l.lower.as_str()).eq([
        "insta", "instagram", "post", "story", "fuzzy",
    ]));

    // `post`, `story`, `fuzzy` are on the required AND spine; `insta` & `instagram` are OR branches.
    for lit in extracted.literals.iter() {
        match lit.lower.as_str() {
            "insta" | "instagram" => assert!(!lit.required),
            "post" | "story" | "fuzzy" => assert!(lit.required),
            other => panic!("unexpected literal {other}"),
        }
    }

    // Trigrams include exact positive literals (`ins`, `sto`, `pos`), exclude negated `install` (`tal`)
    // and exclude fuzzy `fuzzy` (`fuz`, `uzz`, `zzy`) to prevent false negatives in exact trigram prefilters!
    assert!(extracted.trigrams.contains(b"ins"));
    assert!(extracted.trigrams.contains(b"sto"));
    assert!(extracted.trigrams.contains(b"pos"));
    assert!(!extracted.trigrams.contains(b"tal"));
    assert!(!extracted.trigrams.contains(b"fuz"));
    assert!(!extracted.trigrams.contains(b"uzz"));
    assert!(!extracted.trigrams.contains(b"zzy"));

    // DNF has 2 clauses: [insta, post, story, fuzzy] and [instagram, post, story, fuzzy]
    let dnf = &extracted.dnf_clauses;
    let [first, second] = dnf.as_slice() else { panic!("expected two clauses") };
    assert_eq!(first.as_slice(), &[0, 2, 3, 4]);
    assert_eq!(second.as_slice(), &[1, 2, 3, 4]);

    // Double negation restores positive polarity (`!!insta` -> positive `insta`),
    // De Morgan `!(a AND !b)` -> `!a OR b` (`b` is positive non-required, `a` is negative).
    let demorgan = must_ok(parse_query_str("!(alpha AND !beta)", alloc), "De Morgan");
    let dm_pos = must_ok(extract_positive_terms(&demorgan, alloc), "positive terms");
    assert_eq!(dm_pos.literals.len(), 1);
    assert_eq!(dm_pos.literals[0].lower.as_str(), "beta");
    assert!(!dm_pos.literals[0].required);

    // SIMD anchor scan helper via `blaze-memchr`
    let story_lit = must_some(extracted
        .literals
        .iter()
        .find(|l| l.lower.as_str() == "story"), "story literal");
    assert_eq!(story_lit.find_anchor_in(b"hello STORY world"), Some(10));
    assert_eq!(story_lit.find_anchor_in(b"hello world"), None);
}

#[test]
fn edge_cases_near_modifiers_unicode_and_field_nesting() {
    let alloc = test_alloc();

    // Bare NEAR, NEAR/0, reversed boost+fuzzy/slop order, half-open ranges, resolutions
    let e_near = must_ok(parse_query_str("alpha NEAR beta", alloc), "bare NEAR");
    assert_eq!(must_ok(explain_ast(&e_near, alloc), "explain").as_str(), r#""alpha beta"~5"#);

    let e_near0 = must_ok(parse_query_str("alpha NEAR/0 beta", alloc), "NEAR/0");
    assert_eq!(must_ok(explain_ast(&e_near0, alloc), "explain").as_str(), r#""alpha beta""#);

    let e_rev = must_ok(parse_query_str(r#""insta story"^2~4 foo^3~2"#, alloc), "boost before tilde");
    assert_eq!(must_ok(explain_ast(&e_rev, alloc), "explain").as_str(), r#"(AND "insta story"~4^2 foo~2^3)"#);

    // Half-open and inclusive ranges + resolution aliases
    assert_eq!(
        must_ok(parse_query_str("size:..10kb", alloc), "parse range"),
        QueryExpr::Range(RangeFilter::Size(NumRange {
            min: None,
            max: Some(10 * 1024),
            min_inclusive: false,
            max_inclusive: true,
        }))
    );
    assert_eq!(
        must_ok(parse_query_str("size:10kb..", alloc), "parse range"),
        QueryExpr::Range(RangeFilter::Size(NumRange {
            min: Some(10 * 1024),
            max: None,
            min_inclusive: true,
            max_inclusive: false,
        }))
    );
    assert_eq!(
        must_ok(parse_query_str("size:10kb..=2mb", alloc), "parse range"),
        QueryExpr::Range(RangeFilter::Size(NumRange::between(10 * 1024, 2 * 1024 * 1024)))
    );
    assert_eq!(
        must_ok(parse_query_str("res:hd..8k", alloc), "parse range"),
        QueryExpr::Range(RangeFilter::Resolution(NumRange::between(720, 4320)))
    );

    // Field with quoted phrase, regex, fuzzy, and negation of field
    let e_fields = must_ok(parse_query_str(
        r#"transcript:"launch day"~3 fn:/walk_.*/i sym:~query -ext:lock"#,
        alloc,
    ), "rich field combos");
    assert_eq!(
        must_ok(explain_ast(&e_fields, alloc), "explain").as_str(),
        r#"(AND transcript:"launch day"~3 fn:/walk_.*/i sym:query~1 (NOT ext:lock))"#
    );

    // UTF-8 multi-byte characters parse cleanly without panics
    let e_utf8 = must_ok(parse_query_str(r#"café "naïve résumé""#, alloc), "unicode");
    assert_eq!(must_ok(explain_ast(&e_utf8, alloc), "explain").as_str(), r#"(AND café "naïve résumé")"#);

    // Multi-branch cross-language RRF decoding via both blaze-tab and JSON!
    let tab_multi = r#"{branches: [{terms: "instagram story", lang: "en", weight: 1.0}, {terms: "インスタ ストーリー", lang: "ja", weight: 0.9}]}"#;
    let parsed_tab = must_ok(parse_query_tab(tab_multi.as_bytes(), alloc), "multi-branch tab");
    assert_eq!(parsed_tab.branches.len(), 2);
    assert_eq!(parsed_tab.branches[0].terms.as_str(), "instagram story");
    assert_eq!(parsed_tab.branches[0].lang.as_ref().map(|s| s.as_str()), Some("en"));
    assert!((parsed_tab.branches[0].weight - 1.0).abs() < 1e-4);
    assert_eq!(parsed_tab.branches[1].terms.as_str(), "インスタ ストーリー");
    assert_eq!(parsed_tab.branches[1].lang.as_ref().map(|s| s.as_str()), Some("ja"));
    assert!((parsed_tab.branches[1].weight - 0.9).abs() < 1e-4);
    assert!((parsed_tab.rrf_k - 60.0).abs() < 1e-4);

    let json_multi = r#"{"branches":[{"terms":"instagram story","lang":"en","weight":1.0},{"terms":"インスタ ストーリー","lang":"ja","weight":0.9}],"rrf_k":30}"#;
    let parsed_json = must_ok(parse_query_json(json_multi.as_bytes(), alloc), "multi-branch json");
    assert_eq!(parsed_json.branches.len(), 2);
    assert!((parsed_json.rrf_k - 30.0).abs() < 1e-4);

    // Top-level predicates (`must_not`, filters) must be conjoined onto EVERY RRF branch!
    let json_excl = r#"{"branches":[{"terms":"needle"}],"must_not":["secret"]}"#;
    let parsed_excl = must_ok(parse_query_json(json_excl.as_bytes(), alloc), "branch with must_not");
    assert_eq!(parsed_excl.branches.len(), 1);
    let b_ast = must_ok(explain_ast(&parsed_excl.branches[0].expr, alloc), "explain");
    assert!(
        b_ast.as_str().contains("(NOT secret)"),
        "expected top-level must_not conjoined onto branch AST, got: {}",
        b_ast.as_str()
    );
}

#[test]
fn unicode_escapes_and_oversized_operands() {
    let alloc = test_alloc();
    let expr = must_ok(parse_query_str(r#"similar:"界\"面" /文\/字/i "α\"β""#, alloc), "escapes");
    assert_eq!(must_ok(explain_ast(&expr, alloc), "explain").as_str(), r#"(AND similar:"界\"面" /文\/字/i "α\"β")"#);
    assert_eq!(
        parse_query_str("界 NEAR/65536 β", alloc),
        Err(ParseError::InvalidNearSlop { offset: "界 NEAR/".len() }),
    );
    assert_eq!(
        parse_query_str("界 /文\\", alloc),
        Err(ParseError::UnterminatedRegex { start_offset: "界 ".len() }),
    );
    assert_eq!(crate::parse_size_bytes("18446744073709551615tb"), None);
}

#[test]
fn parser_and_schema_error_diagnostics() {
    let alloc = test_alloc();

    // Operator placement & malformed syntax errors
    assert!(matches!(parse_query_str("OR foo", alloc), Err(ParseError::UnexpectedOperator { offset: 0, op: "OR" })));
    assert!(matches!(parse_query_str("AND foo", alloc), Err(ParseError::UnexpectedOperator { offset: 0, op: "AND" })));
    assert!(matches!(parse_query_str("| foo", alloc), Err(ParseError::UnexpectedOperator { offset: 0, op: "|" })));
    assert!(matches!(parse_query_str("foo OR", alloc), Err(ParseError::ExpectedExpr { offset: 6 })));
    assert!(matches!(parse_query_str("foo AND", alloc), Err(ParseError::ExpectedExpr { offset: 7 })));
    assert!(matches!(parse_query_str("()", alloc), Err(ParseError::EmptyGroup { offset: 0 })));
    assert!(matches!(parse_query_str(r#""""#, alloc), Err(ParseError::EmptyPhrase { offset: 0 })));
    assert!(matches!(parse_query_str("//", alloc), Err(ParseError::EmptyRegex { offset: 0 })));
    assert!(matches!(parse_query_str("/abc", alloc), Err(ParseError::UnterminatedRegex { start_offset: 0 })));
    assert!(matches!(parse_query_str("fn:", alloc), Err(ParseError::ExpectedFieldValue { offset: 3, field: "fn" })));
    assert!(matches!(parse_query_str("size:..", alloc), Err(ParseError::InvalidRange { offset: 5, field: "size", .. })));
    assert!(matches!(parse_query_str("similar:", alloc), Err(ParseError::ExpectedFieldValue { offset: 8, field: "similar" })));
    assert!(matches!(parse_query_str("a NEAR/abc b", alloc), Err(ParseError::InvalidNearSlop { offset: 7 })));
    assert!(matches!(parse_query_str("foo~999", alloc), Err(ParseError::InvalidFuzzyDist { offset: 4 })));
    assert!(matches!(parse_query_str("foo^-2", alloc), Err(ParseError::InvalidBoost { offset: 4 })));

    // Schema strictness errors
    assert!(matches!(parse_query_json(b"{ bad json", alloc), Err(SchemaError::Json(_))));
    assert!(matches!(parse_query_tab(b"{ unclosed: [1 2", alloc), Err(SchemaError::Tab(_))));

    // Unknown boost key refused with typo hint
    let bad_boost = must_err(parse_query_tab(br#"{ must: ["x"] boost: { dr: 2 } }"#, alloc), "reject unknown boost");
    match bad_boost {
        SchemaError::Shape(se) => {
            assert_eq!(se.path.as_str(), "boost");
            assert!(se.note.as_str().contains("dir"), "expected typo hint 'dir', got: {}", se.note.as_str());
        }
        other => panic!("expected Shape error, got {other:?}"),
    }

    // Non-positive boost rejected
    let zero_boost = must_err(parse_query_json(br#"{"must": ["x"], "boost": {"dir": 0}}"#, alloc), "reject zero boost");
    assert!(matches!(zero_boost, SchemaError::Shape(_)));

    // Invalid range inside schema names exact path
    let bad_size = must_err(parse_query_json(br#"{"size": "bogus"}"#, alloc), "reject invalid size");
    match bad_size {
        SchemaError::Expr { path, error } => {
            assert_eq!(path.as_str(), "size");
            assert!(matches!(error, ParseError::InvalidRange { field: "size", .. }));
        }
        other => panic!("expected Expr error, got {other:?}"),
    }

    // Invalid kind inside schema names exact indexed path
    let bad_kind = must_err(parse_query_json(br#"{"kind": ["video", "nope"]}"#, alloc), "reject unknown kind");
    match bad_kind {
        SchemaError::Expr { path, error } => {
            assert_eq!(path.as_str(), "kind[1]");
            assert!(matches!(error, ParseError::InvalidFileKind { .. }));
        }
        other => panic!("expected Expr error, got {other:?}"),
    }
}

#[test]
fn positive_extraction_demorgan_and_field_dedup() {
    let alloc = test_alloc();

    // `!(a OR b)` -> both negated -> zero positive literals
    let none_pos = must_ok(parse_query_str("!(alpha OR beta)", alloc), "!(a OR b)");
    let ext0 = must_ok(extract_positive_terms(&none_pos, alloc), "positive terms");
    assert!(ext0.literals.is_empty());
    assert!(ext0.trigrams.is_empty());

    // `!!insta` -> restored positive & required
    let dbl_neg = must_ok(parse_query_str("!!insta", alloc), "!!insta");
    let ext1 = must_ok(extract_positive_terms(&dbl_neg, alloc), "positive terms");
    assert_eq!(ext1.literals.len(), 1);
    assert_eq!(ext1.literals[0].lower.as_str(), "insta");
    assert!(ext1.literals[0].required);

    // Same literal in OR branch and required branch deduplicates with max boost and required=true
    let dup = must_ok(parse_query_str("(story^1.5 OR reel) AND story^4 AND fn:walk", alloc), "dup");
    let ext2 = must_ok(extract_positive_terms(&dup, alloc), "positive terms");
    let story = must_some(ext2.literals.iter().find(|l| l.lower.as_str() == "story" && l.field.is_none()), "unscoped story literal");
    assert!(story.required);
    assert!((story.boost - 4.0).abs() < 1e-6);
    let walk = must_some(ext2.literals.iter().find(|l| l.lower.as_str() == "walk"), "walk literal");
    assert_eq!(walk.field, Some(FieldKind::Fn));
    assert!(walk.required);
}

#[test]
fn escaped_literal_and_schema_clause_preserve_allocation_refusals() {
    use blaze_own::{AllocFailure, Erased, testing::FailAt};

    let scratch = Erased::new(FailAt::at(test_alloc(), 0));
    assert!(matches!(
        parse_query_str(r#"  "a\"b""#, scratch.shared()),
        Err(ParseError::AllocationFailed { offset: 2, source: AllocFailure::Refused { .. } })
    ));

    // Decode the value independently so the refusal hits clause storage,
    // not JSON decoding or cursor traversal.
    let alloc = test_alloc();
    let value = must_ok(blaze_json::read_in(br#"{"size":">1kb"}"#, blaze_json::Limits::SHIPPED, alloc), "valid range query");
    let clauses = Erased::new(FailAt::at(alloc, 0));
    assert!(matches!(
        crate::schema::parse_query_value_in(&value, alloc, clauses.shared()),
        Err(SchemaError::Allocation(AllocFailure::Refused { .. }))
    ));
}

#[test]
fn query_outputs_propagate_refused_allocations() {
    use blaze_own::{AllocFailure, Erased, testing::FailAt};

    let expr = must_ok(parse_query_str("story", test_alloc()), "parse");
    let storage = Erased::new(FailAt::at(test_alloc(), 0));
    assert!(matches!(
        extract_positive_terms(&expr, storage.shared()),
        Err(ParseError::AllocationFailed { source: AllocFailure::Refused { .. }, .. })
    ));
    let output = Erased::new(FailAt::at(test_alloc(), 0));
    assert!(matches!(
        expr.fingerprint(output.shared()),
        Err(crate::explain::ExplainError::Allocation(AllocFailure::Refused { .. }))
    ));
}

#[test]
fn guarded_vec_drops_unvisited_items_on_early_exit() {
    use core::cell::Cell;

    #[derive(Debug)]
    struct Item<'a>(usize, &'a Cell<usize>);
    impl Drop for Item<'_> {
        fn drop(&mut self) {
            self.1.set(self.1.get() + 1);
        }
    }

    let drops = Cell::new(0);
    let mut values = crate::GuardedVec::new_in(test_alloc());
    for index in 0..3 {
        must_ok(values.try_push(Item(index, &drops)), "insert");
    }
    let mut iter = values.into_iter();
    let first = must_some(iter.next(), "first");
    assert_eq!(first.0, 0);
    drop(iter);
    assert_eq!(drops.get(), 2);
    drop(first);
    assert_eq!(drops.get(), 3);
}
