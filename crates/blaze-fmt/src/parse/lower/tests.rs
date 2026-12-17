//! The lowering read through `syntax::view`: every source file of this crate lowers with nothing
//! left unsupported, to the `Debug` recorded in `lowered.txt` (an FNV-1a hash per file, so a
//! node, span, symbol or token that changes shows), and a qualified path's segments come out
//! innermost qualifier first.

use core::fmt::Write as _;
use std::path::{Path, PathBuf};

use test_utils::expect_file;
use syntax::view::{self as ra, AstNode};

use super::{DelimIndex, Lower};
use crate::ast;
use crate::parse::lexer::{self, StripTokens};
use crate::parse::stream::parse_ra;
use crate::span::BytePos;
use crate::span::edition::Edition;

/// The `.rs` files under `dir`, sorted.
fn sources(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).expect("the crate's sources are readable") {
        let path = entry.expect("a directory entry").path();
        if path.is_dir() {
            sources(&path, out);
        } else if path.extension().is_some_and(|e| e == "rs") {
            out.push(path);
        }
    }
    out.sort();
}

/// `src` lexed, parsed and lowered as a whole file of edition 2024, its spans from 0.
fn lowered(src: &str) -> Result<ast::Crate, String> {
    let edition = Edition::Edition2024;
    let stream =
        lexer::lex_token_trees(src, BytePos(0), edition, StripTokens::ShebangAndFrontmatter)
            .map_err(|e| format!("lex: {} at {:?}", e.message, e.span))?;
    let delims = DelimIndex::new(&stream);
    let parse = parse_ra(src, edition.to_ra(), parser::TopEntryPoint::SourceFile)
        .map_err(|(at, message)| format!("parse: {message} at {at}"))?;
    let file = ra::SourceFile::cast(parse.root()).expect("a source file parses to one");
    let lower = Lower::new(BytePos(0), edition, &delims);
    let krate = lower.krate(file);
    lower
        .finish()
        .map_err(|u| format!("lower: {} at {:?}", u.message, u.span))?;
    Ok(krate)
}

#[test]
fn every_source_file_lowers_as_recorded() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files = Vec::new();
    sources(&root.join("src"), &mut files);
    let mut record = String::new();
    let mut failed = String::new();
    for path in &files {
        let rel = path.strip_prefix(root).expect("under the crate").display();
        let src = std::fs::read_to_string(path).expect("a source file is UTF-8");
        match lowered(&src) {
            Ok(krate) => {
                // FNV-1a over the `Debug` text: a hash that no toolchain bump changes.
                let mut hash = blaze_hash::Fnv1a64::new();
                write!(hash, "{krate:?}").expect("hashing does not fail");
                writeln!(record, "{rel} {} {:016x}", krate.items.len(), hash.get()).unwrap();
            }
            Err(why) => writeln!(failed, "{rel}: {why}").unwrap(),
        }
    }
    assert!(failed.is_empty(), "files that did not lower:\n{failed}");
    expect_file!["lowered.txt"].assert_eq(&record);
}

/// Each path expression of `src`'s first function as its qualified self's position and its
/// segments' names.
fn paths(src: &str) -> Vec<(Option<usize>, Vec<String>)> {
    let edition = Edition::Edition2024;
    let stream = lexer::lex_token_trees(src, BytePos(0), edition, StripTokens::Nothing)
        .expect("the test source lexes");
    let delims = DelimIndex::new(&stream);
    let parse = parse_ra(src, edition.to_ra(), parser::TopEntryPoint::SourceFile)
        .expect("the test source parses");
    let lower = Lower::new(BytePos(0), edition, &delims);
    let found = parse
        .root()
        .descendants()
        .filter_map(ra::PathExpr::cast)
        .filter_map(|e| e.path())
        .map(|p| {
            let (qself, path) = lower.path(p);
            let names = path
                .segments
                .iter()
                .map(|s| s.ident.name.as_str().to_owned())
                .collect();
            (qself.map(|q| q.position), names)
        })
        .collect();
    assert!(lower.finish().is_ok(), "the test source lowers");
    found
}

#[test]
fn qualified_paths_run_from_the_innermost_qualifier() {
    let got = paths("fn f() { a; a::b::c; ::d::e; <T as Tr<u8>>::x::y; <T>::z; }");
    let want: Vec<(Option<usize>, Vec<String>)> = [
        (None, &["a"][..]),
        (None, &["a", "b", "c"]),
        (None, &["{{root}}", "d", "e"]),
        (Some(1), &["Tr", "x", "y"]),
        (Some(0), &["z"]),
    ]
    .into_iter()
    .map(|(q, names)| (q, names.iter().map(|n| (*n).to_owned()).collect()))
    .collect();
    assert_eq!(got, want);
}

/// Exercise the formatter's parser, lowering and printer on both passes.
fn formatted_twice(src: &str, width: usize) -> String {
    let mut config = crate::Config::default();
    config.set().max_width(width);
    let format = |code: &str| {
        crate::format_code_block(code, &config, false)
            .expect("the block parses and fits the configured width")
            .snippet
    };
    let first = format(src);
    assert_eq!(format(&first), first, "second pass changed {src}");
    first
}

#[test]
fn chain_spans_share_the_receiver_start_but_not_the_rhs() {
    let src = "源.read().match{} /* keep */ |> f(a) |> g(b)";
    let base = BytePos(37);
    let edition = Edition::Edition2024;
    let stream = lexer::lex_token_trees(src, base, edition, StripTokens::Nothing)
        .expect("the mixed chain lexes");
    let delims = DelimIndex::new(&stream);
    let parse = parse_ra(src, edition.to_ra(), parser::TopEntryPoint::Expr)
        .expect("the mixed chain parses");
    let lower = Lower::new(base, edition, &delims);
    let root = lower.expr(ra::Expr::cast(parse.root()).expect("an expression"));
    assert!(lower.finish().is_ok());
    let mut link = &*root;
    for rhs in ["g(b)", "f(a)"] {
        let ast::ExprKind::Binary(_, left, right) = &link.kind else {
            panic!("expected a pipe");
        };
        let start = src.find(rhs).expect("pipe stage");
        assert_eq!(right.span.lo(), base.checked_add(start).unwrap());
        assert_eq!(right.span.hi(), base.checked_add(start + rhs.len()).unwrap());
        assert_eq!(left.span.lo(), base);
        link = left;
    }
    let ast::ExprKind::Match(receiver, ..) = &link.kind else {
        panic!("expected a postfix match");
    };
    assert_eq!(receiver.span.lo(), base);
    assert_eq!(receiver.span.hi(), base.checked_add("源.read()".len()).unwrap());
}

#[test]
fn excessive_chains_and_delimiters_are_refused_before_lowering() {
    for suffix in [".read()", ".match{}", " |> f()"] {
        let src = format!("fn f() {{ x{} }}", suffix.repeat(600));
        assert!(lowered(&src).is_err(), "accepted excessive {suffix} nesting");
    }
    let src = format!("fn f() {{ {}x{} }}", "(".repeat(300), ")".repeat(300));
    assert!(lowered(&src).is_err());
}

#[test]
fn short_pipes_preserve_arguments_and_grouping() {
    for (src, want) in [
        ("x|>f(a)", "x |> f(a)"),
        ("x|>f(a,_)", "x |> f(a, _)"),
        ("x|>f(a)|>g(b)", "x |> f(a) |> g(b)"),
        ("(x|>f(a))+y", "(x |> f(a)) + y"),
        ("x||y|>f(_)", "x || y |> f(_)"),
    ] {
        assert_eq!(formatted_twice(src, 100), want);
    }
}

#[test]
fn long_pipes_break_before_each_operator() {
    assert_eq!(
        formatted_twice("input_records|>normalize(config,_)|>summarize(key)", 36),
        "input_records\n    |> normalize(config, _)\n    |> summarize(key)",
    );
    let matched = formatted_twice("input_records|>normalize(config,_)|>match{_=>y}", 36);
    assert!(matched.contains("\n    |> match {"), "{matched}");
    assert!(matched.contains("_ => y,"), "{matched}");
    assert_eq!(
        formatted_twice("input_records_from_cache.match{_=>y}", 32),
        "input_records_from_cache\n    .match {\n        _ => y,\n    }",
    );
}

#[test]
fn pipes_and_match_headers_keep_comments_on_each_side_of_the_operator() {
    for (src, want) in [
        ("x/* a */|>/* b */f(a,_)", "x /* a */ |> /* b */ f(a, _)"),
        ("x/* a */./* b */match{}", "x /* a */ . /* b */ match {}"),
        ("x/* a */|>/* b */match{}", "x /* a */ |> /* b */ match {}"),
    ] {
        assert_eq!(formatted_twice(src, 100), want);
    }

    for (src, want) in [
        ("x|>f(a)// left\n|>// right\ng(b,_)", "x |> f(a) // left |> // right g(b, _)"),
        ("x// left\n.// right\nmatch{}", "x // left . // right match {}"),
        ("x// left\n|>// right\nmatch{}", "x // left |> // right match {}"),
    ] {
        let formatted = formatted_twice(src, 36);
        assert!(formatted.contains("// left\n"), "{formatted}");
        assert!(formatted.contains("// right\n"), "{formatted}");
        assert_eq!(formatted.split_whitespace().collect::<Vec<_>>().join(" "), want);
    }
}

#[test]
fn empty_matches_reserve_the_statement_semicolon() {
    // The enclosing main block adds four columns. Only the semicolon overflows.
    for (src, header, want) in [
        ("input_records.match{};", "input_records.match {}", "input_records\n    .match {};"),
        ("input_records|>match{};", "input_records |> match {}", "input_records\n    |> match {};"),
    ] {
        assert_eq!(formatted_twice(src, 4 + header.len()), want);
    }
}

#[test]
fn match_headers_preserve_the_scrutinee_position() {
    for (src, want) in [
        ("match x{}", "match x {}"),
        ("x.match{}", "x.match {}"),
        ("x|>match{}", "x |> match {}"),
        ("x.match{_=>y}", "x.match {\n    _ => y,\n}"),
        ("x|>match{_=>y}", "x |> match {\n    _ => y,\n}"),
        ("x|>f(a)|>match{_=>y}", "x |> f(a) |> match {\n    _ => y,\n}"),
        ("(x|>f(a)).match{}", "(x |> f(a)).match {}"),
        ("(return x).match{}", "(return x).match {}"),
        ("(x+y).match{}", "(x + y).match {}"),
        ("x.match{}.match{_=>y}", "x.match {}.match {\n    _ => y,\n}"),
        (
            "a.b().match{Some(n) if n>0=>n,_=>0}",
            "a.b().match {\n    Some(n) if n > 0 => n,\n    _ => 0,\n}",
        ),
    ] {
        assert_eq!(formatted_twice(src, 100), want);
    }
}

#[test]
fn match_chains_keep_suffixes_and_comments() {
    let chain = formatted_twice("x.foo().match{_=>y}.bar()", 100);
    assert!(chain.starts_with("x.foo().match {\n    _ => y,\n}"));
    assert!(chain.ends_with(".bar()"));
    let nested = formatted_twice("x.match{_=>y.match{_=>z}}", 100);
    assert!(nested.starts_with("x.match {\n    _ =>"));
    assert!(nested.contains("y.match {"));
    assert!(nested.contains("_ => z,"));
    for src in [
        "x /* keep */ |> f(a, _)",
        "x /* keep */ .match { _ => y }",
        "x |> match { /* keep */ _ => y }",
    ] {
        let formatted = formatted_twice(src, 100);
        assert_eq!(formatted.matches("/* keep */").count(), 1, "{formatted}");
    }
}
