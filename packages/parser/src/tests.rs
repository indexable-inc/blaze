mod comptime;
mod compute;
mod do_expr;
mod kotlin_ergonomics;
mod lang_2040;
mod lex_once;
mod nightly_items;
mod outline_lex;
mod prefix_entries;
mod regions_using;
mod row_poly;
mod top_entries;
mod verify;
mod views;

use std::{
    fmt::Write,
    fs,
    path::{Path, PathBuf},
};

use test_utils::expect_file;

use crate::{Edition, LexedStr, TopEntryPoint};

#[global_allocator]
static ALLOC: blaze_alloc_count::Counting = blaze_alloc_count::Counting;

#[rustfmt::skip]
#[path = "../test_data/generated/runner.rs"]
mod runner;

/// Names the case a panic under it came from: said as the guard unwinds, after the panic's own
/// message. Replaces `stdx::panic_context` (a process-wide panic hook and a string per case).
struct Case<D: core::fmt::Debug>(D);

impl<D: core::fmt::Debug> Drop for Case<D> {
    fn drop(&mut self) {
        if std::thread::panicking() {
            #[expect(clippy::print_stderr, reason = "a failing test's context, while it unwinds")]
            {
                eprintln!("in case {:?}", self.0);
            }
        }
    }
}

#[track_caller]
fn read_fixture(path: &Path) -> String {
    match fs::read_to_string(path) {
        Ok(text) => text,
        Err(error) => panic!("reading {}: {error}", path.display()),
    }
}

fn infer_edition(file_path: &Path) -> Edition {
    let file_content = read_fixture(file_path);
    if let Some(edition) = file_content.strip_prefix("//@ edition: ") {
        let Ok(edition) = edition[..4].parse() else {
            panic!("invalid edition directive in {}", file_path.display());
        };
        edition
    } else {
        Edition::CURRENT
    }
}

#[test]
fn lex_ok() {
    for case in TestCase::list("lexer/ok") {
        let _case = Case(&case.rs);
        let actual = lex(&case.text, infer_edition(&case.rs));
        expect_file![case.rast].assert_eq(&actual)
    }
}

#[test]
fn lex_err() {
    for case in TestCase::list("lexer/err") {
        let _case = Case(&case.rs);
        let actual = lex(&case.text, infer_edition(&case.rs));
        expect_file![case.rast].assert_eq(&actual)
    }
}

fn lex(text: &str, edition: Edition) -> String {
    let lexed = LexedStr::new(edition, text);

    let mut res = String::new();
    for i in 0..lexed.len() {
        let kind = lexed.kind(i);
        let text = lexed.text(i);
        let error = lexed.error(i);

        let error = error.map(|err| format!(" error: {err}")).unwrap_or_default();
        assert_eq!(writeln!(res, "{kind:?} {text:?}{error}"), Ok(()));
    }
    res
}

/// The parser's own sources, as real Rust text.
fn sources() -> Vec<String> {
    let mut dirs = vec![Path::new(env!("CARGO_MANIFEST_DIR")).join("src")];
    let mut out = Vec::new();
    while let Some(dir) = dirs.pop() {
        let entries = match fs::read_dir(&dir) {
            Ok(entries) => entries,
            Err(error) => panic!("reading directory {}: {error}", dir.display()),
        };
        for entry in entries {
            let path = match entry {
                Ok(entry) => entry.path(),
                Err(error) => panic!("reading entry in {}: {error}", dir.display()),
            };
            if path.is_dir() {
                dirs.push(path);
            } else if path.extension().is_some_and(|it| it == "rs") {
                out.push(read_fixture(&path));
            }
        }
    }
    assert!(out.iter().any(|it| it == include_str!("tests.rs")), "the parser's sources are found");
    out
}

/// A warm lex allocates nothing: its two columns (the tokens and the checkpoints) are the
/// worker's `u32` scratch, back on the shelf since the lex before at the size it grew to, and
/// the byte classes its `u64` scratch. A text with a lexer error is left out, whose message may
/// be formatted; nine in ten real files have none.
#[test]
fn a_warm_lex_allocates_nothing() {
    let texts = sources();
    let mut clean = 0;
    for text in &texts {
        let lexed = LexedStr::new(Edition::CURRENT, text);
        if lexed.errors().next().is_some() {
            continue;
        }
        drop(lexed);
        clean += 1;
        blaze_alloc_count::assert_at_most(0, "a warm lex of a source file", || {
            LexedStr::new(Edition::CURRENT, text)
        });
    }
    assert!(clean * 10 >= texts.len() * 9, "{clean} of {} files lex cleanly", texts.len());
}

/// A lex dropped on another thread warms that thread: its columns go to the shelf of the
/// thread that drops it, the token column on top.
#[test]
fn a_lex_dropped_on_another_thread_gives_it_the_columns() {
    let text = "fn f(a: u32) -> u32 { a + 1 }\n".repeat(1000);
    let lexed = LexedStr::new(Edition::CURRENT, &text);
    let tokens = lexed.len() + 1;
    std::thread::scope(|scope| {
        scope.spawn(move || {
            drop(lexed);
            let first = crate::scratch::lend_u32s();
            let second = crate::scratch::lend_u32s();
            assert!(first.capacity() >= tokens, "the token column, on top");
            assert!(second.capacity() >= tokens / 16 + usize::from(tokens % 16 != 0), "the checkpoint column under it");
        });
    });
}

/// A text denser than the columns are sized for grows them by doubling, not per token: a
/// megabyte of `;` is a million tokens in columns sized for a third of that, so two doublings
/// of each, and one growth of the scratch for the classes if the thread's is smaller.
#[test]
fn a_dense_text_grows_the_columns_by_doubling() {
    let text = ";".repeat(1 << 20);
    let lexed = blaze_alloc_count::assert_at_most(7, "lexing a megabyte of `;`", || {
        LexedStr::new(Edition::CURRENT, &text)
    });
    assert_eq!(lexed.len(), 1 << 20);
}

#[test]
fn parse_ok() {
    for case in TestCase::list("parser/ok") {
        let _case = Case(&case.rs);
        let (actual, errors) = parse(TopEntryPoint::SourceFile, &case.text, Edition::CURRENT);
        assert!(!errors, "errors in an OK file {}:\n{actual}", case.rs.display());
        expect_file![case.rast].assert_eq(&actual);
    }
}

#[test]
fn parse_err() {
    for case in TestCase::list("parser/err") {
        let _case = Case(&case.rs);
        let (actual, errors) = parse(TopEntryPoint::SourceFile, &case.text, Edition::CURRENT);
        assert!(errors, "no errors in an ERR file {}:\n{actual}", case.rs.display());
        expect_file![case.rast].assert_eq(&actual)
    }
}

fn parse(entry: TopEntryPoint, text: &str, edition: Edition) -> (String, bool) {
    let lexed = LexedStr::new(edition, text);
    let input = lexed.to_input(edition);
    let output = entry.parse(&input);

    let mut buf = String::new();
    let mut errors = Vec::new();
    let mut indent = String::new();
    let mut depth = 0;
    let mut len = 0;
    lexed.intersperse_trivia(&output, &mut |step| match step {
        crate::StrStep::Token { kind, text } => {
            assert!(depth > 0);
            len += text.len();
            assert_eq!(writeln!(buf, "{indent}{kind:?} {text:?}"), Ok(()));
        }
        crate::StrStep::Enter { kind } => {
            assert!(depth > 0 || len == 0);
            depth += 1;
            assert_eq!(writeln!(buf, "{indent}{kind:?}"), Ok(()));
            indent.push_str("  ");
        }
        crate::StrStep::Exit => {
            assert!(depth > 0);
            depth -= 1;
            indent.pop();
            indent.pop();
        }
        crate::StrStep::Error { msg, pos } => {
            assert!(depth > 0);
            errors.push(format!("error {pos}: {msg}\n"))
        }
    });
    assert_eq!(
        len,
        text.len(),
        "didn't parse all text.\nParsed:\n{}\n\nAll:\n{}\n",
        &text[..len],
        text
    );

    for (token, msg) in lexed.errors() {
        let pos = lexed.text_start(token);
        errors.push(format!("error {pos}: {msg}\n"));
    }

    let has_errors = !errors.is_empty();
    for e in errors {
        buf.push_str(&e);
    }
    (buf, has_errors)
}

/// The tree's lines without their indentation, and the errors.
fn parse_lines(text: &str, edition: Edition) -> (Vec<String>, Vec<String>) {
    let (out, _) = parse(TopEntryPoint::SourceFile, text, edition);
    let (errors, tree): (Vec<_>, Vec<_>) =
        out.lines().map(|it| it.trim_start().to_owned()).partition(|it| it.starts_with("error "));
    (tree, errors)
}

#[track_caller]
fn clean(text: &str) -> Vec<String> {
    let (tree, errors) = parse_lines(text, Edition::CURRENT);
    assert!(errors.is_empty(), "{text}: {errors:#?}\n{tree:#?}");
    tree
}

fn has_run(lines: &[String], run: &[&str]) -> bool {
    lines.windows(run.len()).any(|window| window.iter().zip(run).all(|(a, b)| a == b))
}

#[test]
fn ordinary_identifiers_and_blaze_only_syntax() {
    use crate::{Extensions, Step, SyntaxKind};

    let text = "fn f() { let pkg = 1; let inv = 2; }";
    for name in ["pkg", "inv"] {
        assert_eq!(SyntaxKind::from_contextual_keyword(name, Edition::CURRENT), None);
        let token = format!("IDENT {name:?}");
        assert!(clean(text).contains(&token));
        assert!(lang_2040::blaze_lines(text).contains(&token));
    }
    for src in [
        "struct S(pub (T));",
        "struct S(pub (T), u32);",
        "struct S(pub(crate) u32);",
        "struct S(pub(pkg) u32);",
        "pub(pkg) fn f() {}",
        "pub(in pkg) fn f() {}",
    ] {
        lang_2040::blaze_nodes(src, |_, _| {});
    }
    for src in [
        "struct S(pub(pkg) u32);",
        "fn f(x: T = value) {}",
        "fn f(&self.{cache.entry}) {}",
        "fn f() { let ok = x is Some(v); }",
        "unsafe(ffi) fn inner() {}",
        "fn f() { unsafe(ptr) {} }",
        "type Positive = i32 where self > 0;",
    ] {
        let input = LexedStr::new(Edition::Edition2024, src).to_input(Edition::Edition2024);
        let output = TopEntryPoint::SourceFile.parse(input.tokens().with_extensions(Extensions::NONE));
        assert!(output.iter().any(|step| matches!(step, Step::Error { .. })), "{src}");
    }
}

#[test]
fn tuple_field_is_can_name_a_type_or_start_a_refinement() {
    use crate::SyntaxKind::{MACRO_TYPE, PAREN_TYPE, PATH_TYPE, PATTERN_TYPE, VISIBILITY_INNER};

    for &(source, expected) in crate::grammar::TUPLE_FIELD_IS_CASES {
        let mut nodes = Vec::new();
        lang_2040::blaze_nodes(source, |parents, kind| {
            if kind == PAREN_TYPE {
                assert_eq!(parents.last(), Some(&PATTERN_TYPE), "{source}");
            }
            if matches!(kind, VISIBILITY_INNER | PATTERN_TYPE | PAREN_TYPE | PATH_TYPE | MACRO_TYPE) {
                nodes.push(kind);
            }
        });
        assert_eq!(nodes, expected, "{source}");
    }
}

fn check_blaze_error(text: &str) {
    let mut rejected = false;
    lang_2040::blaze_steps(text, |step| rejected |= matches!(step, crate::StrStep::Error { .. }));
    assert!(rejected, "{text}");
}

#[test]
fn is_patterns_leave_joint_inequality_to_the_binary_expression() {
    for (source, pattern) in [
        ("fn f() { let ok = x is E::A != flag; }", "PATH_PAT"),
        ("fn f() { let ok = x is Foo != bar; }", "IDENT_PAT"),
    ] {
        let tree = lang_2040::blaze_lines(source);
        for node in ["BIN_EXPR", "LET_EXPR", "NEQ \"!=\""] {
            assert_eq!(tree.iter().filter(|line| *line == node).count(), 1, "{tree:#?}");
        }
        assert!(has_run(&tree, &["IS_KW \"is\"", "WHITESPACE \" \"", pattern]), "{tree:#?}");
        assert!(!tree.iter().any(|line| line == "MACRO_PAT"));
    }
}

#[test]
fn inclusive_is_ranges_require_an_upper_bound() {
    for range in ["1..=", "1...", "..="] {
        for expression in [format!("(x is {range})"), format!("x is {range} || ready")] {
            let source = format!("fn f() {{ let ok = {expression}; }}");
            let mut errors = Vec::new();
            lang_2040::blaze_steps(&source, |step| {
                if let crate::StrStep::Error { msg, .. } = step {
                    errors.push(msg.to_owned());
                }
            });
            assert_eq!(errors, ["expected an upper bound for an inclusive range pattern"], "{source}");
        }
    }
}

#[test]
fn return_type_ranges_leave_clauses_and_bodies_to_the_function() {
    use crate::SyntaxKind::{
        self, BLOCK_EXPR, EFFECT_ROW, FN, IDENT_PAT, LITERAL_PAT, PATH_PAT, RANGE_PAT, SPEC_CLAUSE,
        USING_CLAUSE,
    };

    let cases: &[(&str, &[SyntaxKind], &[SyntaxKind])] = &[
        ("fn f() -> (u32) is 1.. using () { 1 }", &[LITERAL_PAT], &[USING_CLAUSE, BLOCK_EXPR]),
        (
            "fn f<E>() -> (u32) is 1..=LIMIT ! E { 1 }",
            &[LITERAL_PAT, IDENT_PAT],
            &[EFFECT_ROW, BLOCK_EXPR],
        ),
        (
            "fn f<E>() -> (u32) is 1..=m::LIMIT ! E { 1 }",
            &[LITERAL_PAT, PATH_PAT],
            &[EFFECT_ROW, BLOCK_EXPR],
        ),
        ("fn f() -> u32 is 1.. using {} { 1 }", &[LITERAL_PAT], &[USING_CLAUSE, BLOCK_EXPR]),
        (
            "fn f() -> u32 is 1.. using {} ! {} { 1 }",
            &[LITERAL_PAT],
            &[USING_CLAUSE, EFFECT_ROW, BLOCK_EXPR],
        ),
        ("fn f() -> u32 is 1..using {}", &[LITERAL_PAT, IDENT_PAT], &[BLOCK_EXPR]),
        ("fn f() -> u32 is 1..using { 1 }", &[LITERAL_PAT, IDENT_PAT], &[BLOCK_EXPR]),
        ("fn f() -> u32 is 1..using::MAX { 1 }", &[LITERAL_PAT, PATH_PAT], &[BLOCK_EXPR]),
        ("fn f() -> u32 is 1..requires::MAX { 1 }", &[LITERAL_PAT, PATH_PAT], &[BLOCK_EXPR]),
        (
            "fn f() -> u32 is 1..requires using cap: Cap { 1 }",
            &[LITERAL_PAT, IDENT_PAT],
            &[USING_CLAUSE, BLOCK_EXPR],
        ),
        (
            "fn f() -> u32 is 1..requires using (cap: Cap) { 1 }",
            &[LITERAL_PAT, IDENT_PAT],
            &[USING_CLAUSE, BLOCK_EXPR],
        ),
        (
            "fn f() -> u32 is 1..requires using { cap: Cap } { 1 }",
            &[LITERAL_PAT, IDENT_PAT],
            &[USING_CLAUSE, BLOCK_EXPR],
        ),
        (
            "fn f() -> u32 is 1..requires using {} { 1 }",
            &[LITERAL_PAT, IDENT_PAT],
            &[USING_CLAUSE, BLOCK_EXPR],
        ),
        (
            "fn f() -> u32 is 1..requires using {} / {} { 1 }",
            &[LITERAL_PAT, IDENT_PAT],
            &[USING_CLAUSE, EFFECT_ROW, BLOCK_EXPR],
        ),
        (
            "fn f() -> u32 is 1.. requires using() { 1 }",
            &[LITERAL_PAT],
            &[SPEC_CLAUSE, BLOCK_EXPR],
        ),
        (
            "fn f() -> u32 is 1..requires / {} { 1 }",
            &[LITERAL_PAT, IDENT_PAT],
            &[EFFECT_ROW, BLOCK_EXPR],
        ),
        ("trait Api { fn f() -> u32 is 1..requires; }", &[LITERAL_PAT, IDENT_PAT], &[]),
        ("fn f() -> u32 is 1.. ensures(true) { 1 }", &[LITERAL_PAT], &[SPEC_CLAUSE, BLOCK_EXPR]),
        ("fn f() -> (u32) is 1..=LIMIT { 1 }", &[LITERAL_PAT, IDENT_PAT], &[BLOCK_EXPR]),
    ];
    for &(source, bounds, siblings) in cases {
        let mut endpoints = Vec::new();
        let mut children = Vec::new();
        lang_2040::blaze_nodes(source, |parents, kind| {
            if parents.last() == Some(&RANGE_PAT) {
                endpoints.push(kind);
            }
            if matches!(kind, USING_CLAUSE | EFFECT_ROW | SPEC_CLAUSE | BLOCK_EXPR) {
                assert_eq!(parents.last(), Some(&FN), "{source}");
                children.push(kind);
            }
        });
        assert_eq!(endpoints, bounds, "{source}");
        assert_eq!(children, siblings, "{source}");
    }
}

#[test]
fn impl_qualified_path_accepts_a_refined_type_anchor() {
    for source in ["impl <u8 is 1 as Tr>::Assoc {}", "impl <u8 is ::m::LIMIT as Tr>::Assoc {}"] {
        let tree = lang_2040::blaze_lines(source);
        assert!(
            has_run(&tree, &["TYPE_ANCHOR", "L_ANGLE \"<\"", "PATTERN_TYPE", "PATH_TYPE"]),
            "{source}: {tree:#?}"
        );
        assert!(!tree.iter().any(|line| line == "GENERIC_PARAM_LIST"), "{source}: {tree:#?}");
    }
}

#[test]
fn not_null_requires_a_pattern_type() {
    for expression in ["p is !null", "p is (!null)", "p is Some(!null)"] {
        check_blaze_error(&format!("fn f() {{ let ok = {expression}; }}"));
    }
    let tree = lang_2040::blaze_lines("fn f(p: *const u8 is !null) {}");
    assert!(has_run(&tree, &["PATTERN_TYPE", "PTR_TYPE"]), "{tree:#?}");
    assert!(tree.iter().any(|line| line == "NOT_NULL"), "{tree:#?}");
}

#[test]
fn direct_parameter_defaults_belong_to_function_definitions() {
    for text in [
        "fn connect(host: Url, timeout: u64 = 5000) {}",
        "trait Api { fn connect(&self, timeout: u64 = choose(1, 2)); }",
        "fn f(x: u32 where x >= 1 = 4, y: u32 = { 2 + 3 }) {}",
        "fn f(#[attr] comptime x: usize = 3) {}",
    ] {
        let tree = lang_2040::blaze_lines(text);
        assert!(tree.iter().any(|line| line == "PARAM"), "{text}: {tree:#?}");
        assert!(tree.iter().any(|line| line == "EQ \"=\""), "{text}: {tree:#?}");
    }
    for text in [
        "fn f(x: i32 = ) {}",
        "fn f(x: i32 = , y: i32) {}",
        "fn f(self: T = value) {}",
        "fn f(_: T = value) {}",
        "fn f((x, y): Pair = value) {}",
        "fn f(args: ... = value) {}",
        "type F = fn(x: u32 = 1);",
        "fn f() { let c = |x: u32 = 1| x; }",
    ] {
        check_blaze_error(text);
    }
}

#[test]
fn receiver_view_projections_are_single_field_names() {
    for receiver in [
        "&self.{a, b}",
        "&mut self.{cache, names}",
        "&'a mut self.{.. - cache.entries - names.first}",
        "&self.{cache.entries, mut names.first}",
    ] {
        let tree = lang_2040::blaze_lines(&format!("fn f<'a>({receiver}) {{}}"));
        assert_eq!(tree.iter().filter(|line| *line == "NAME_REF").count(), 2, "{tree:#?}");
        if receiver.contains("cache.entries") {
            assert!(has_run(&tree, &["NAME_REF", "IDENT \"cache\"", "DOT \".\"", "IDENT \"entries\""]));
        }
    }
    check_blaze_error("fn f(&self.{cache.}) {}");
}

const LABELED_LOOP_IN_BREAK: &str = "parentheses are required around this expression to avoid confusion with a labeled break expression";

/// rustc's `parse_expr_break`: the labeled loop is the value of an unlabeled `break`, with
/// `LabeledLoopInBreak` where the loop ends.
#[test]
fn a_break_of_a_labeled_loop_takes_it_as_its_value() {
    let text = "fn f() -> u32 { loop { break 'a: loop { break 'a 42; }; } }";
    let (tree, errors) = parse_lines(text, Edition::CURRENT);
    assert!(
        has_run(
            &tree,
            &[
                "BREAK_EXPR",
                "BREAK_KW \"break\"",
                "WHITESPACE \" \"",
                "LOOP_EXPR",
                "LABEL",
                "LIFETIME",
                "LIFETIME_IDENT \"'a\"",
                "COLON \":\"",
            ],
        ),
        "{tree:#?}"
    );
    assert!(
        has_run(&tree, &["BREAK_EXPR", "BREAK_KW \"break\"", "WHITESPACE \" \"", "LIFETIME"]),
        "the inner `break 'a 42` keeps its label: {tree:#?}"
    );
    let Some(start) = text.find("42; }") else {
        panic!("missing labeled loop tail in {text}");
    };
    let end = start + "42; }".len();
    assert_eq!(errors, [format!("error {end}: {LABELED_LOOP_IN_BREAK}")]);
}

/// Each loop and a block after the label, in every edition; a label before anything else is
/// the label's own error, not this one; a labeled break with a labeled value is no error.
#[test]
fn every_labeled_value_of_a_break_is_parenthesized() {
    for edition in Edition::iter() {
        for value in ["'a: loop {}", "'a: while x {}", "'a: for x in y {}", "'a: {}"] {
            let text = format!("fn f() {{ loop {{ break {value}; }} }}");
            let (tree, errors) = parse_lines(&text, edition);
            let Some(start) = text.find(value) else {
                panic!("missing {value} in {text}");
            };
            let end = start + value.len();
            assert_eq!(errors, [format!("error {end}: {LABELED_LOOP_IN_BREAK}")], "{value}");
            assert!(!tree.iter().any(|it| it == "ERROR"), "{value}: {tree:#?}");
        }
        let (_, errors) = parse_lines("fn f() { loop { break 'a: 1; } }", edition);
        assert!(errors.iter().any(|it| it.ends_with("expected a loop or block")), "{errors:?}");
        assert!(!errors.iter().any(|it| it.ends_with(LABELED_LOOP_IN_BREAK)), "{errors:?}");
        let (_, errors) = parse_lines("fn f() { 'b: loop { break 'b 'a: loop {}; } }", edition);
        assert_eq!(errors, Vec::<String>::new());
    }
}

/// rustc's lexer before 2021 gives a `macro_rules!` matcher `'r`, `#`, `lt` for `'r#lt` and
/// `c`, `"x"` for `c"x"` (tests/ui/lifetimes/raw/three-tokens.rs); the tree has them as tokens.
#[test]
fn a_raw_lifetime_and_a_c_string_are_split_before_2021() {
    let text = "macro_rules! m { ('r # lt) => {}; (c \"x\") => {}; }\nm!('r#lt);\nm!(c\"x\");\n";
    for edition in [Edition::Edition2015, Edition::Edition2018] {
        let (tree, errors) = parse_lines(text, edition);
        assert_eq!(errors, Vec::<String>::new(), "{edition:?}");
        assert!(
            has_run(
                &tree,
                &["L_PAREN \"(\"", "LIFETIME_IDENT \"'r\"", "POUND \"#\"", "IDENT \"lt\""]
            ),
            "{edition:?}: {tree:#?}"
        );
        assert!(
            has_run(&tree, &["L_PAREN \"(\"", "IDENT \"c\"", "STRING \"\\\"x\\\"\""]),
            "{edition:?}: {tree:#?}"
        );
    }
    for edition in [Edition::Edition2021, Edition::Edition2024] {
        let (tree, _) = parse_lines(text, edition);
        assert!(tree.iter().any(|it| it == "LIFETIME_IDENT \"'r#lt\""), "{edition:?}");
        assert!(tree.iter().any(|it| it == "C_STRING \"c\\\"x\\\"\""), "{edition:?}");
    }
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct TestCase {
    rs: PathBuf,
    rast: PathBuf,
    text: String,
}

impl TestCase {
    fn list(path: &'static str) -> Vec<TestCase> {
        let crate_root_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
        let test_data_dir = crate_root_dir.join("test_data");
        let dir = test_data_dir.join(path);

        let mut res = Vec::new();
        let read_dir = fs::read_dir(&dir)
            .unwrap_or_else(|err| panic!("can't `read_dir` {}: {err}", dir.display()));
        for file in read_dir {
            let file = match file {
                Ok(file) => file,
                Err(error) => panic!("reading entry in {}: {error}", dir.display()),
            };
            let path = file.path();
            if path.extension().unwrap_or_default() == "rs" {
                let rs = path;
                let rast = rs.with_extension("rast");
                let text = read_fixture(&rs);
                res.push(TestCase { rs, rast, text });
            }
        }
        res.sort();
        res
    }
}

#[track_caller]
fn run_and_expect_no_errors(path: &str) {
    run_and_expect_no_errors_with_edition(path, Edition::CURRENT)
}

#[track_caller]
fn run_and_expect_errors(path: &str) {
    run_and_expect_errors_with_edition(path, Edition::CURRENT)
}

#[track_caller]
fn run_and_expect_no_errors_with_edition(path: &str, edition: Edition) {
    let path = PathBuf::from(path);
    let text = read_fixture(&path);
    let (actual, errors) = parse(TopEntryPoint::SourceFile, &text, edition);
    assert!(!errors, "errors in an OK file {}:\n{actual}", path.display());
    let mut p = PathBuf::from("..");
    p.push(path);
    p.set_extension("rast");
    expect_file![p].assert_eq(&actual)
}

#[track_caller]
fn run_and_expect_errors_with_edition(path: &str, edition: Edition) {
    let path = PathBuf::from(path);
    let text = read_fixture(&path);
    let (actual, errors) = parse(TopEntryPoint::SourceFile, &text, edition);
    assert!(errors, "no errors in an ERR file {}:\n{actual}", path.display());
    let mut p = PathBuf::from("..");
    p.push(path);
    p.set_extension("rast");
    expect_file![p].assert_eq(&actual)
}

/// Every entry point of the grammar finishes on every token sequence: windows of the parser's
/// own sources, changed the ways `blaze-fuzz` changes bytes (truncated, a token's kind or
/// jointness changed, tokens inserted, removed, repeated or spliced from another source), and
/// made-up sequences. This is the fuzz target over `TopEntryPoint` and `PrefixEntryPoint` as a
/// property test: `fuzz/Cargo.toml`, where targets are registered, was being edited by another
/// lane, and `blaze-fuzz`'s counting allocator cannot share a test binary with this one's.
mod termination {
    use std::{
        sync::{
            Arc,
            atomic::{AtomicUsize, Ordering},
        },
        time::Duration,
    };

    use blaze_ids::rng::SplitMix64;

    use crate::{Edition, Input, LexedStr, PrefixEntryPoint, Reparser, SyntaxKind, TopEntryPoint};

    /// How many changed sequences are parsed, unless `BLAZE_FUZZ_RUNS` says.
    const RUNS: usize = 2_000;
    /// The longest window taken of a source.
    const WINDOW: usize = 256;
    /// How long all the runs may take before one is taken to be stuck.
    const DEADLINE: Duration = Duration::from_secs(300);

    const TOP: [TopEntryPoint; 7] = [
        TopEntryPoint::SourceFile,
        TopEntryPoint::MacroStmts,
        TopEntryPoint::MacroItems,
        TopEntryPoint::Pattern,
        TopEntryPoint::Type,
        TopEntryPoint::Expr,
        TopEntryPoint::MetaItem,
    ];
    const PREFIX: [PrefixEntryPoint; 10] = [
        PrefixEntryPoint::Vis,
        PrefixEntryPoint::Block,
        PrefixEntryPoint::Stmt,
        PrefixEntryPoint::Pat,
        PrefixEntryPoint::PatTop,
        PrefixEntryPoint::Ty,
        PrefixEntryPoint::Expr,
        PrefixEntryPoint::Path,
        PrefixEntryPoint::Item,
        PrefixEntryPoint::MetaItem,
    ];

    /// A token as `Input::token` gives it: kind, contextual kind, edition, joint, fragment
    /// start.
    type Token = (SyntaxKind, SyntaxKind, Edition, bool, bool);

    /// What tokens may be: every kind the lexer gives the parser, and for identifiers every
    /// contextual kind.
    struct Alphabet {
        kinds: Vec<SyntaxKind>,
        contextual: Vec<SyntaxKind>,
        editions: Vec<Edition>,
    }

    impl Alphabet {
        fn new() -> Alphabet {
            let kinds: Vec<SyntaxKind> = (SyntaxKind::EOF.raw() + 1..=SyntaxKind::SHEBANG.raw())
                .map(SyntaxKind::from)
                .filter(|&kind| !kind.is_trivia())
                .collect();
            // The binder keywords are numbered after the nodes and are contextual only: the
            // lexer hands them to the parser as an identifier's contextual kind, never as a kind.
            let mut contextual: Vec<SyntaxKind> = kinds
                .iter()
                .copied()
                .chain([SyntaxKind::UNWRAP_BINDER_KW, SyntaxKind::WRAP_BINDER_KW])
                .filter(|&kind| Edition::iter().any(|edition| kind.is_contextual_keyword(edition)))
                .collect();
            contextual.push(SyntaxKind::IDENT);
            Alphabet { kinds, contextual, editions: Edition::iter().collect() }
        }

        fn token(&self, random: &mut SplitMix64, edition: Edition) -> Token {
            let kind = self.kinds[random.index(self.kinds.len())];
            let contextual = if kind == SyntaxKind::IDENT {
                self.contextual[random.index(self.contextual.len())]
            } else {
                SyntaxKind::EOF
            };
            (kind, contextual, edition, random.index(2) == 0, random.index(16) == 0)
        }

        /// Changes `tokens` in one of the ways a damaged or a made-up input differs from a
        /// written one.
        fn change(
            &self,
            random: &mut SplitMix64,
            tokens: &mut Vec<Token>,
            known: &[Vec<Token>],
            edition: Edition,
        ) {
            let at = random.index(tokens.len());
            match random.index(8) {
                0 => tokens.truncate(at),
                1 if !tokens.is_empty() => tokens[at].3 ^= true,
                2 if !tokens.is_empty() => tokens[at] = self.token(random, edition),
                3 => tokens.insert(at, self.token(random, edition)),
                4 if !tokens.is_empty() => _ = tokens.remove(at),
                // An opening or closing delimiter repeated: deep nesting, or many closers.
                5 => {
                    let delimiter = [
                        SyntaxKind::L_CURLY,
                        SyntaxKind::L_PAREN,
                        SyntaxKind::L_BRACK,
                        SyntaxKind::L_ANGLE,
                        SyntaxKind::R_CURLY,
                        SyntaxKind::R_PAREN,
                        SyntaxKind::R_BRACK,
                        SyntaxKind::R_ANGLE,
                    ][random.index(8)];
                    let token = (delimiter, SyntaxKind::EOF, edition, false, false);
                    let count = 1 + random.index(64);
                    tokens.splice(at..at, (0..count).map(|_| token));
                }
                6 => {
                    let other = &known[random.index(known.len())];
                    let from = random.index(other.len());
                    let to = (from + random.index(WINDOW)).min(other.len());
                    tokens.splice(at.., other[from..to].iter().copied());
                }
                _ => {
                    for _ in 0..random.index(16) {
                        let token = self.token(random, edition);
                        tokens.insert(random.index(tokens.len() + 1), token);
                    }
                }
            }
        }
    }

    fn fill(input: &mut Input, tokens: &[Token]) {
        input.clear();
        for (i, &(kind, contextual, edition, joint, fragment)) in tokens.iter().enumerate() {
            if kind == SyntaxKind::IDENT {
                input.push_ident(contextual, edition);
            } else {
                input.push(kind, edition);
            }
            if joint {
                assert_eq!(input.was_joint(), Ok(()));
            }
            if fragment {
                assert_eq!(input.mark_fragment_start(i), Ok(()));
            }
        }
    }

    /// Parses `input` with every entry point, full and as an outline.
    fn parse_everywhere(input: &Input) {
        for entry in TOP {
            let _case = super::Case(entry);
            entry.parse(input);
            entry.parse_outline(input);
        }
        for entry in PREFIX {
            let _case = super::Case(entry);
            entry.parse(input);
        }
        let _case = super::Case("Reparser::top_level_item");
        Reparser::top_level_item().parse(input);
        let _case = super::Case("Reparser::trait_item");
        Reparser::trait_item().parse(input);
    }

    fn run(done: &AtomicUsize) {
        let alphabet = Alphabet::new();
        let known: Vec<Vec<Token>> = super::sources()
            .iter()
            .enumerate()
            .map(|(i, text)| {
                let edition = alphabet.editions[i % alphabet.editions.len()];
                let input = LexedStr::new(edition, text).to_input(edition);
                (0..input.len()).map(|i| input.token(i)).collect()
            })
            .collect();
        let runs = std::env::var("BLAZE_FUZZ_RUNS").ok().and_then(|it| it.parse().ok());
        let mut random = SplitMix64::new(0x9e37_79b9_7f4a_7c15);
        let mut input = Input::with_capacity(4 * WINDOW);
        for run in 0..runs.unwrap_or(RUNS) {
            let edition = alphabet.editions[random.index(alphabet.editions.len())];
            let mut tokens = match run % 4 {
                // Made up: no source under it.
                0 => (0..random.index(64)).map(|_| alphabet.token(&mut random, edition)).collect(),
                _ => {
                    let source = &known[run % known.len()];
                    let from = random.index(source.len());
                    let to = (from + 1 + random.index(WINDOW)).min(source.len());
                    source[from..to].to_vec()
                }
            };
            for _ in 0..=random.index(4) {
                alphabet.change(&mut random, &mut tokens, &known, edition);
            }
            let _case = super::Case((run, &tokens));
            fill(&mut input, &tokens);
            parse_everywhere(&input);
            done.store(run + 1, Ordering::Relaxed);
        }
    }

    #[test]
    fn every_entry_point_finishes_on_every_input() {
        let done = Arc::new(AtomicUsize::new(0));
        let (finished, wait) = blaze_core::chan::unbounded();
        let worker = {
            let done = Arc::clone(&done);
            std::thread::spawn(move || {
                run(&done);
                _ = finished.send(());
            })
        };
        match wait.recv_timeout(DEADLINE) {
            Ok(()) => {
                if let Err(panic) = worker.join() {
                    std::panic::resume_unwind(panic);
                }
            }
            Err(blaze_core::chan::RecvTimeoutError::Disconnected) => match worker.join() {
                Ok(()) => unreachable!("the runs end by sending"),
                Err(panic) => std::panic::resume_unwind(panic),
            },
            Err(blaze_core::chan::RecvTimeoutError::Timeout) => panic!(
                "run {} did not finish within {DEADLINE:?}: the grammar loops without starting \
                 a node, making an error or consuming a token",
                done.load(Ordering::Relaxed)
            ),
        }
    }
}

/// A warm parse takes its event list and its forward-parent list from the thread's scratch
/// (`event::lend_events`, `event::ForwardParents`), so of the general-purpose allocator it asks
/// only for the output's words, which live until the tree is built.
mod warm_parse {
    use crate::{Edition, LexedStr, TopEntryPoint};

    #[test]
    fn a_warm_parse_allocates_nothing() {
        for text in super::sources() {
            let lexed = LexedStr::new(Edition::CURRENT, &text);
            let input = lexed.to_input(Edition::CURRENT);
            drop(TopEntryPoint::SourceFile.parse(&input));
            drop(TopEntryPoint::SourceFile.parse_outline(&input));
            blaze_alloc_count::assert_at_most(
                0,
                "a warm parse of one of the parser's sources",
                || TopEntryPoint::SourceFile.parse(&input),
            );
            blaze_alloc_count::assert_at_most(
                0,
                "a warm outline of one of the parser's sources",
                || TopEntryPoint::SourceFile.parse_outline(&input),
            );
        }
    }

    /// The thread keeps the larger of two event lists: a small parse after a large one leaves
    /// the large one warm.
    #[test]
    fn a_small_parse_keeps_the_large_list_warm() {
        let large = "fn f() { let x = (1, 2, 3); x.0 + x.1 * x.2; }\n".repeat(200);
        let small = "fn g() {}";
        let large = LexedStr::new(Edition::CURRENT, &large).to_input(Edition::CURRENT);
        let small = LexedStr::new(Edition::CURRENT, small).to_input(Edition::CURRENT);
        drop(TopEntryPoint::SourceFile.parse(&large));
        drop(TopEntryPoint::SourceFile.parse(&small));
        blaze_alloc_count::assert_at_most(0, "a large parse after a small one", || {
            TopEntryPoint::SourceFile.parse(&large)
        });
    }
}

#[test]
fn trait_item_reparser_handles_rust_2015_anonymous_and_pattern_params() {
    use crate::{Edition, LexedStr, OutlineStep, Reparser, Step};

    let error_count = |reparser: Reparser, edition: Edition, src: &str| -> usize {
        let lexed = LexedStr::new(edition, src);
        let input = lexed.to_input(edition);
        let output = reparser.parse_outline(input.tokens());
        output
            .steps()
            .filter(|step| matches!(step, OutlineStep::Step(Step::Error { .. })))
            .count()
    };

    // Positive controls in Rust 2015 under Reparser::trait_item():
    for src in [
        "fn hash_word(&mut self, Self);",
        "fn more(&self, u32, &[u8], &mut [u8], *const u8, *mut u8, (u32, u64), [u8; 4], Option<fn(i32) -> bool>, impl Copy, #[allow(unused)] u32);",
        "fn paths(&self, std::fmt::Formatter<'_>, <Self as Trait>::Assoc, fn(x: i32) -> bool, impl Iterator<Item: Clone>);",
        "fn pats(&self, (a, b): (u32, u64), [c, d]: [u8; 2], ref x: u32, ref mut y: u32, S { f: z }: S) {}",
    ] {
        let errs = error_count(Reparser::trait_item(), Edition::Edition2015, src);
        assert_eq!(errs, 0, "2015 trait_item `{src}` unexpected {errs} errors");
    }

    // Large tuple pattern (>4096 tokens before `:`) must still be recognized as a pattern param.
    let pat_elems = "a, ".repeat(2100);
    let ty_elems = "u8, ".repeat(2100);
    let large_pat = format!("fn big(&self, ({pat_elems}z): ({ty_elems}u8)) {{}}");
    let large_errs = error_count(Reparser::trait_item(), Edition::Edition2015, &large_pat);
    assert_eq!(large_errs, 0, "2015 trait_item >4096-token pattern param unexpected {large_errs} errors");

    // Negative controls: 2018+ trait_item MUST reject anonymous parameters.
    for edition in [Edition::Edition2018, Edition::Edition2021, Edition::Edition2024] {
        let errs = error_count(Reparser::trait_item(), edition, "fn hash_word(&mut self, Self);");
        assert!(errs > 0, "{edition:?} trait_item must reject anonymous param `Self`");
    }

    // Negative control: 2015 top_level_item MUST reject anonymous parameters.
    for src in ["fn hash_word(&mut self, Self);", "fn bad(u32) {}"] {
        let errs = error_count(Reparser::top_level_item(), Edition::Edition2015, src);
        assert!(errs > 0, "2015 top_level_item `{src}` must reject anonymous param");
    }
}

/// Parses `text` and verifies every byte was consumed and every entered node was exited,
/// returning all parse and lex error messages without building an indented tree dump.
fn parse_errors_only(entry: TopEntryPoint, text: &str) -> Vec<String> {
    let lexed = LexedStr::new(Edition::CURRENT, text);
    let input = lexed.to_input(Edition::CURRENT);
    let output = entry.parse(&input);

    let mut errors = Vec::new();
    let mut depth = 0usize;
    let mut len = 0usize;
    lexed.intersperse_trivia(&output, &mut |step| match step {
        crate::StrStep::Token { text, .. } => {
            assert!(depth > 0);
            len += text.len();
        }
        crate::StrStep::Enter { .. } => {
            assert!(depth > 0 || len == 0);
            depth += 1;
        }
        crate::StrStep::Exit => {
            assert!(depth > 0);
            depth -= 1;
        }
        crate::StrStep::Error { msg, .. } => {
            assert!(depth > 0);
            errors.push(msg.to_owned());
        }
    });
    assert_eq!(depth, 0, "unbalanced Enter/Exit steps");
    assert_eq!(len, text.len(), "didn't parse all text");
    for (_, msg) in lexed.errors() {
        errors.push(msg.to_owned());
    }
    errors
}

#[test]
fn array_repeat_requires_a_count() {
    for valid in ["[]", "[1,]", "[1; 0]"] {
        assert!(parse_errors_only(TopEntryPoint::Expr, valid).is_empty());
    }
    let errors = parse_errors_only(TopEntryPoint::Expr, "[1;]");
    assert!(errors.iter().any(|e| e == "expected expression"));
}

#[test]
fn negative_const_argument_requires_a_literal() {
    assert!(parse_errors_only(TopEntryPoint::Type, "S<-1>").is_empty());
    for text in ["S<->", "S<-, T>"] {
        let errors = parse_errors_only(TopEntryPoint::Type, text);
        assert!(errors.iter().any(|e| e == "expected a literal after `-`"));
    }
}

#[test]
fn incomplete_builtin_expr_reports_an_error() {
    for text in ["builtin #", "builtin # unknown"] {
        let errors = parse_errors_only(TopEntryPoint::Expr, text);
        assert!(errors.iter().any(|e| e.contains("expected a builtin expression")));
    }
}

#[test]
fn missing_view_field_preserves_the_closing_brace() {
    for fields in ["mut", "-", ".. -", ".. -, a"] {
        let text = format!("fn f(s: &S.{{{fields}}}, t: u8) {{}}");
        let errors = parse_errors_only(TopEntryPoint::SourceFile, &text);
        assert_eq!(errors.len(), 1, "{text}: {errors:?}");
        assert!(errors.iter().any(|e| e.starts_with("expected a field name")));
    }
}

#[test]
fn ref_binding_consumes_at_most_one_mut() {
    assert!(parse_errors_only(TopEntryPoint::Pattern, "ref mut x").is_empty());
    let errors = parse_errors_only(TopEntryPoint::Pattern, "ref mut mut x");
    assert!(errors.iter().any(|e| e == "expected a name"));
}

/// Long `else if` chains and deeply nested macro token trees parse iteratively in O(1) call
/// stack without hitting the recursion depth limit or overflowing a 2 MiB thread stack.
#[test]
fn deep_iterative_constructs_parse_without_errors() -> std::io::Result<()> {
    let worker = std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            // 5,204-arm `else if` chain (matches rustc's stress test).
            let mut else_if = String::from("fn f(x: u32) -> u32 {\n    if x == 0 { 0 }");
            for i in 1..5_204 {
                assert_eq!(writeln!(else_if, " else if x == {i} {{ {i} }}"), Ok(()));
            }
            else_if.push_str(" else { 0 }\n}\n");
            let errors = parse_errors_only(TopEntryPoint::SourceFile, &else_if);
            assert!(
                errors.is_empty(),
                "5,204-arm else-if had errors: {:?}",
                &errors[..errors.len().min(5)]
            );

            // Deeply nested macro token tree (`token_tree` is iterative).
            let mut tt = String::from("m!");
            tt.push_str(&"(".repeat(2_000));
            tt.push('x');
            tt.push_str(&")".repeat(2_000));
            tt.push(';');
            let errors = parse_errors_only(TopEntryPoint::SourceFile, &tt);
            assert!(
                errors.is_empty(),
                "deep token tree had errors: {:?}",
                &errors[..errors.len().min(5)]
            );
        })?;
    if let Err(panic) = worker.join() {
        std::panic::resume_unwind(panic);
    }
    Ok(())
}

/// Hostile deeply nested syntax in every recursive grammar family stops cleanly at the parser's
/// recursion limit with `"recursion limit exceeded"` instead of overflowing a 2 MiB stack.
#[test]
fn hostile_deep_nesting_hits_recursion_limit_cleanly() -> std::io::Result<()> {
    let worker = std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let binders = format!("{}Copy{}", "for<U: ".repeat(600), "> ".repeat(600));
            let cases = [
                (
                    "array_expr",
                    format!("fn f() {{ {}1{} }}", "[".repeat(2_000), "]".repeat(2_000)),
                ),
                (
                    "paren_expr",
                    format!("fn f() {{ {}1{} }}", "(".repeat(2_000), ")".repeat(2_000)),
                ),
                (
                    "block_expr",
                    format!("fn f() {{ {}1{} }}", "{".repeat(2_000), "}".repeat(2_000)),
                ),
                ("unary_expr", format!("fn f() {{ {}x; }}", "&".repeat(2_000))),
                ("nested_fn", format!("{}{}", "fn f() { ".repeat(500), "}".repeat(500))),
                (
                    "nested_let_else",
                    format!(
                        "fn f() {{ {}1{} }}",
                        "let _ = 1 else { ".repeat(500),
                        "; }".repeat(500)
                    ),
                ),
                ("nested_mod", format!("{}{}", "mod m { ".repeat(500), "}".repeat(500))),
                ("paren_type", format!("type T = {}u8{};", "(".repeat(2_000), ")".repeat(2_000))),
                ("for_type", format!("type T = {binders}fn();")),
                ("for_bound", format!("fn f<T: {binders}>() {{}}")),
                (
                    "generic_arg",
                    format!("type T = {}u8{};", "Foo<".repeat(2_000), ">".repeat(2_000)),
                ),
                (
                    "paren_pat",
                    format!("fn f({}_{}: ()) {{}}", "(".repeat(2_000), ")".repeat(2_000)),
                ),
                ("use_tree", format!("use {}a{};", "{".repeat(2_000), "}".repeat(2_000))),
            ];

            for (name, src) in &cases {
                let errors = parse_errors_only(TopEntryPoint::SourceFile, src);
                assert!(
                    errors.iter().any(|e| e == "recursion limit exceeded"),
                    "{name}: expected recursion limit error, got {errors:?}"
                );
            }
        })?;
    if let Err(panic) = worker.join() {
        std::panic::resume_unwind(panic);
    }
    Ok(())
}
