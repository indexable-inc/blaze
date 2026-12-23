mod records;

use std::{
    fs,
    path::{Path, PathBuf},
};

use core::num::{NonZeroU32, NonZeroUsize};

use ast::{HasModuleItem, HasName};
use bstd::{
    io::{Io, Limits, SimWorld},
    par::{self, Grain},
};
use test_utils::expect_file;
use parser::Edition;
use core::fmt::Write as _;
use test_utils::{bench, bench_fixture, repo_root};

mod uniq;

use crate::{AstNode, SourceFile, SyntaxError, Text, TextRange, TextSize, ast, fuzz};

/// The test pool's workers: a fixed count, so a test's split does not read the machine.
const WORKERS: NonZeroU32 = match NonZeroU32::new(8) {
    Some(count) => count,
    None => panic!("eight workers"),
};
/// Items a chunk of a test's loop takes at least: a file each is parsed in whole.
const GRAIN_ITEMS: NonZeroUsize = match NonZeroUsize::new(4) {
    Some(count) => count,
    None => panic!("four items"),
};
/// Each chunk's task's frame: the work allocates nothing in it.
const CHUNK_FRAME: usize = 1 << 16;

/// `make` of every item, the items at once on a pool of [`WORKERS`] test workers
/// (`bstd::par::map_into`): the results in the items' order. An item that panics fails the
/// loop, and this panics naming the chunk's failure.
pub(crate) fn par_map<T: Sync, O: Send>(items: &[T], make: impl Fn(&T) -> O + Sync) -> Vec<O> {
    let io = Io::simulated(SimWorld::new(0, Limits::USUAL));
    io.with_test_workers(WORKERS, |cx| {
        let mut out: Vec<Option<O>> = items.iter().map(|_| None).collect();
        let grain = Grain::new(GRAIN_ITEMS, CHUNK_FRAME);
        // A scope is linear: it is joined before either result is looked at.
        let scope = cx.scope();
        let mapped = par::map_into(cx, &scope, items, &mut out, grain, |item| Some(make(item)));
        let joined = scope.join(cx);
        mapped.unwrap_or_else(|error| panic!("a test's parallel loop: {error}"));
        joined.unwrap_or_else(|error| panic!("a test's parallel loop's scope: {error}"));
        out.into_iter()
            .map(|it| match it {
                Some(value) => value,
                None => panic!("map_into must write every item's result"),
            })
            .collect()
    })
}

#[test]
fn parse_smoke_test() {
    let code = r#"
fn main() {
    println!("Hello, world!")
}
    "#;

    let parse = SourceFile::parse(code, Edition::CURRENT);
    // eprintln!("{:#?}", parse.syntax_node());
    assert!(parse.ok().is_ok());
}

#[test]
fn match_forms_share_the_scrutinee_and_arms() {
    for (text, dot, pipe) in [
        ("match x.foo() { 0 => 1, _ => 2 }", false, false),
        ("x.foo().match { 0 => 1, _ => 2 }", true, false),
        ("x.foo() |> match { 0 => 1, _ => 2 }", false, true),
    ] {
        let Ok(ast::Expr::MatchExpr(m)) = ast::Expr::parse(text, Edition::CURRENT).ok() else {
            panic!("{text}")
        };
        assert_eq!(m.is_postfix(), dot);
        assert_eq!(m.dot_token().is_some(), dot);
        assert_eq!(m.pipe_gt_token().is_some(), pipe);
        let Some(keyword) = m.match_token() else { panic!("missing match keyword in {text}") };
        let Some(expr) = m.expr() else { panic!("missing scrutinee in {text}") };
        let Some(arms) = m.match_arm_list() else { panic!("missing match arms in {text}") };
        assert_eq!(keyword.text(), "match");
        assert_eq!(expr.syntax().text(), "x.foo()");
        assert_eq!(arms.arms().count(), 2);
        assert_eq!(m.syntax().text(), text);
    }
}

#[test]
fn pipe_placeholder_is_a_direct_argument_of_the_target() {
    for (text, expected) in [
        ("x |> f", false),
        ("x |> f(a)", false),
        ("x |> f(a, _)", true),
        ("x |> obj.f(_, a)", true),
        ("x |> f(g(_))", false),
        ("x + f(_)", false),
    ] {
        let Ok(ast::Expr::BinExpr(bin)) = ast::Expr::parse(text, Edition::CURRENT).ok() else {
            panic!("{text}")
        };
        assert_eq!(bin.has_placeholder(), expected, "{text}");
    }
}

#[test]
fn pipes_group_left_between_assignment_and_logic() {
    for assignment in ["=", "+="] {
        let text = format!("out {assignment} a + b < c || d |> f |> g");
        let Ok(ast::Expr::BinExpr(assign)) = ast::Expr::parse(&text, Edition::CURRENT).ok() else {
            panic!("{text}")
        };
        let Some(op) = assign.op_token() else { panic!("{text}") };
        assert_eq!(op.text(), assignment);
        let Some(ast::Expr::BinExpr(outer)) = assign.rhs() else { panic!("{text}") };
        assert_eq!(outer.op_kind(), Some(ast::BinaryOp::Pipe));
        let Some(last) = outer.rhs() else { panic!("{text}") };
        assert_eq!(last.syntax().text(), "g");
        let Some(ast::Expr::BinExpr(inner)) = outer.lhs() else { panic!("{text}") };
        assert_eq!(inner.op_kind(), Some(ast::BinaryOp::Pipe));
        let Some(first) = inner.lhs() else { panic!("{text}") };
        let Some(middle) = inner.rhs() else { panic!("{text}") };
        assert_eq!(first.syntax().text(), "a + b < c || d");
        assert_eq!(middle.syntax().text(), "f");
    }
}

#[test]
fn statements_that_are_no_expression_parse_as_macro_statements() {
    let text = "let x = 1; x + 1";
    assert!(!ast::Expr::parse(text, Edition::CURRENT).errors().is_empty());
    let parse = ast::MacroStmts::parse(text, Edition::CURRENT);
    assert_eq!(parse.errors(), Vec::<SyntaxError>::new());
    assert!(parse.tree().statements().next().is_some());
    assert!(!ast::MacroStmts::parse("let = ;", Edition::CURRENT).errors().is_empty());
}

#[test]
fn a_reparse_onto_a_known_edit_is_the_whole_parse() {
    let before = "fn f() { 1 }\nfn g() {}\n";
    let after = "fn f() { 12 }\nfn g() {}\n";
    let insert_at = TextSize::from(10);
    for outline in [false, true] {
        let parse = |text: &str| match outline {
            true => SourceFile::parse_outline(text, Edition::CURRENT),
            false => SourceFile::parse_shared(text, Edition::CURRENT),
        };
        let old = parse(before);
        let new = old.reparse_onto(TextRange::empty(insert_at), after, Edition::CURRENT);
        assert_eq!(new, parse(after));
        assert_eq!(new, old.reparse_to(after, Edition::CURRENT));
        assert_eq!(new.errors_with_bodies(), parse(after).errors_with_bodies());
    }
}

#[test]
fn a_weak_parse_upgrades_to_the_same_parse_while_the_tree_is_held() {
    let parse = SourceFile::parse("fn f() { 1 + }", Edition::CURRENT);
    let weak = parse.downgrade();
    let Some(upgraded) = weak.upgrade() else { panic!("the parse holds its tree") };
    assert_eq!(upgraded, parse);
    assert_eq!(upgraded.errors(), parse.errors());
}

#[test]
fn benchmark_parser() {
    if std::env::var("RUN_SLOW_BENCHES").is_err() {
        return;
    }

    let data = bench_fixture::glorious_old_parser();
    let tree = {
        let _b = bench("parsing");
        let p = SourceFile::parse(&data, Edition::CURRENT);
        assert!(p.errors().is_empty());
        assert_eq!(p.tree().syntax.text_range().len(), 352474.into());
        p.tree()
    };

    {
        let _b = bench("tree traversal");
        let fn_names =
            tree.syntax().descendants().filter_map(ast::Fn::cast).filter_map(|f| f.name()).count();
        assert_eq!(fn_names, 268);
    }
}

#[test]
fn validation_tests() {
    dir_tests(&test_data_dir(), &["parser/validation"], "rast", |text, path| {
        let parse = SourceFile::parse(text, Edition::CURRENT);
        let errors = parse.errors();
        assert_errors_are_present(&errors, path);
        parse.debug_dump()
    });
}

#[test]
fn parser_fuzz_tests() {
    for (_, text) in collect_rust_files(&test_data_dir(), &["parser/fuzz-failures"]) {
        fuzz::check_parser(&text)
    }
}

#[test]
fn reparse_fuzz_tests() {
    for (path, text) in collect_rust_files(&test_data_dir(), &["reparse/fuzz-failures"]) {
        let Some(check) = fuzz::CheckReparse::from_data(text.as_bytes()) else {
            panic!("invalid reparse fixture at {}", path.display());
        };
        check.run();
    }
}

/// The syntax extensions a file that is its own crate's root turns on with its inner
/// attributes (`#![blaze::uniq]`, `#![blaze::error_unions]`, `#![blaze::records]`), as that
/// crate would parse it: crates/blaze-real/extensions holds one-file programs that do. Every
/// other file is parsed under none, its crate's (blaze's crates turn none on).
fn own_gates(text: &str) -> crate::Extensions {
    let gates = [
        ("#![blaze::uniq]", crate::Extensions::UNIQ),
        ("#![blaze::error_unions]", crate::Extensions::ERROR_UNIONS),
        ("#![blaze::records]", crate::Extensions::RECORDS),
    ];
    text.lines()
        .map(str::trim)
        .filter_map(|line| gates.iter().find(|(attr, _)| line == *attr))
        .fold(crate::Extensions::NONE, |on, (_, gate)| on.with(*gate))
}

/// Test that Rust-analyzer can parse and validate the rust-analyzer
#[test]
fn self_hosting_parsing() -> std::io::Result<()> {
    let crates_dir = repo_root()?.join("crates");

    let mut files = Vec::new();
    let mut work = vec![crates_dir];
    while let Some(dir) = work.pop() {
        for entry in dir.read_dir()? {
            let entry = entry?;
            let file_type = entry.file_type()?;
            let path = entry.path();
            let file_name = &path.file_name().unwrap_or_default().to_str().unwrap_or_default();
            let is_hidden = file_name.starts_with('.');
            if !is_hidden {
                if file_type.is_dir() {
                    work.push(path);
                } else if file_type.is_file() && file_name.ends_with(".rs") {
                    files.push(path);
                }
            }
        }
    }

    files.retain(|path| {
        // Get all files which are not in the packages/syntax/test_data folder
        !path.components().any(|component| component.as_os_str() == "test_data")
    });

    assert!(
        files.len() > 100,
        "self_hosting_parsing found too few files - is it running in the right directory?"
    );

    let errors: Vec<(PathBuf, Vec<SyntaxError>)> = par_map(&files, |file| {
        let text = read_text(file);
        match SourceFile::parse_shared_with(text.as_str(), Edition::CURRENT, own_gates(&text)).ok()
        {
            Ok(_) => None,
            Err(err) => Some((file.clone(), err)), // clone: the path of a file that failed
        }
    })
    .into_iter()
    .flatten()
    .collect();

    if !errors.is_empty() {
        let errors = errors.into_iter().fold(String::new(), |mut acc, (path, err)| {
            let Some(first) = err.first() else { panic!("no error for {}", path.display()) };
            assert!(writeln!(acc, "{}: {first:?}", path.display()).is_ok());
            acc
        });
        panic!("Parsing errors:\n{errors}\n");
    }
    Ok(())
}

/// An outline is the full parse once walked: through the cursor, which parses each lazy body
/// the first time it walks into it, the same tree, and with its bodies the same errors.
#[test]
fn outline_is_the_full_parse() -> std::io::Result<()> {
    let root = repo_root()?;
    let mut files = collect_rust_files(
        &root.join("packages/parser/test_data"),
        &["parser/ok", "parser/inline/ok"],
    );
    let mut sources = Vec::new();
    for dir in ["packages/syntax/src", "packages/parser/src"] {
        rust_files_under(&root.join(dir), &mut sources)?;
    }
    files.extend(sources.into_iter().map(|path| {
        let text = read_text(&path);
        (path, text)
    }));
    assert!(files.len() > 100, "the parser's test data and the sources of syntax and parser");

    let lazies: usize = par_map(&files, |(path, text)| {
        let full = SourceFile::parse(&text, Edition::CURRENT);
        let outline = SourceFile::parse_outline(Text::from(text.as_str()), Edition::CURRENT);
        let tree = outline.syntax_tree().flat().clone();
        let _ = outline.errors();
        assert!(
            tree.lazies().all(|at| !tree.is_parsed(at)),
            "{}: `errors` parsed a body",
            path.display()
        );

        let elements = |root: crate::SyntaxNode| {
            root.preorder_with_tokens()
                .filter_map(|event| match event {
                    crate::WalkEvent::Enter(it) => Some((it.kind(), it.text_range())),
                    crate::WalkEvent::Leave(_) => None,
                })
                .collect::<Vec<_>>()
        };
        assert_eq!(
            elements(outline.syntax_node()),
            elements(full.syntax_node()),
            "{}: the elements",
            path.display()
        );
        assert_eq!(
            format!("{:#?}", outline.tree().syntax()),
            format!("{:#?}", full.tree().syntax()),
            "{}: the dump",
            path.display()
        );
        assert_eq!(
            sorted_errors(outline.errors_with_bodies()),
            sorted_errors(full.errors()),
            "{}: the errors",
            path.display()
        );
        tree.lazies().count()
    })
    .into_iter()
    .sum();
    assert!(lazies > 1000, "the outlines left {lazies} bodies lazy");
    Ok(())
}

#[test]
fn outline_leaves_bodies_lazy() {
    let text = "
fn f() { 1 }
impl S {
    fn g(&self) -> u8 { 2 }
}
const C: () = { fn h() {} };
fn m() -> u8 { if true { 1 } else { 2 } }
fn k() { #[a] }
";
    let outline = SourceFile::parse_outline(Text::from(text), Edition::CURRENT);
    let tree = outline.syntax_tree().flat().clone();
    let lazy: Vec<&str> = tree.lazies().map(|at| &text[tree.range(at)]).collect();
    assert_eq!(lazy, ["{ 1 }", "{ 2 }", "{}", "{ if true { 1 } else { 2 } }"]);
    let errors = sorted_errors(outline.errors());
    assert!(!errors.is_empty(), "the attribute without an item in `k`, parsed in full");
    assert!(tree.lazies().all(|at| !tree.is_parsed(at)));

    let fns: Vec<ast::Fn> = outline
        .tree()
        .items()
        .filter_map(|it| {
            if let ast::Item::Fn(it) = it {
                return Some(vec![it]);
            }
            let ast::Item::Impl(it) = it else { return None };
            Some(
                it.assoc_item_list()?
                    .assoc_items()
                    .filter_map(|it| {
                        let ast::AssocItem::Fn(it) = it else { return None };
                        Some(it)
                    })
                    .collect(),
            )
        })
        .flatten()
        .collect();
    let names: Vec<_> = fns
        .iter()
        .map(|it| {
            let Some(name) = it.name() else { panic!("missing function name") };
            (name.to_string(), it.body_is_lazy())
        })
        .collect();
    assert_eq!(
        names,
        [
            ("f".to_owned(), true),
            ("g".to_owned(), true),
            ("m".to_owned(), true),
            ("k".to_owned(), false)
        ]
    );
    assert!(tree.lazies().all(|at| !tree.is_parsed(at)), "finding the bodies parsed one");

    assert_eq!(sorted_errors(outline.errors_with_bodies()), errors, "the bodies have none");
    assert!(tree.lazies().all(|at| tree.is_parsed(at)));
    let Some(method) = fns.get(2) else { panic!("missing method m") };
    let Some(m) = method.body() else { panic!("missing body of m") };
    assert!(method.body_is_lazy() && m.tail_expr().is_some());
}

fn sorted_errors(errors: Vec<SyntaxError>) -> Vec<(crate::TextRange, String)> {
    let mut errors: Vec<_> = errors.into_iter().map(|it| (it.range(), it.to_string())).collect();
    errors.sort_by(|(a, x), (b, y)| (a.start(), a.end(), x).cmp(&(b.start(), b.end(), y)));
    errors
}

/// The `.rs` files under `dir`, at any depth.
pub(crate) fn rust_files_under(dir: &Path, acc: &mut Vec<PathBuf>) -> std::io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            rust_files_under(&path, acc)?;
        } else if path.extension().unwrap_or_default() == "rs" {
            acc.push(path);
        }
    }
    Ok(())
}

#[test]
fn crate_prefix_in_nested_use_lists() {
    let text = "use {{crate::a, crate::b}, m::{{crate::c, crate::d}}, crate::e};";
    let errors = SourceFile::parse(text, Edition::CURRENT).errors();
    assert_eq!(errors.len(), 2, "{errors:?}");
    for (error, path) in errors.iter().zip(["crate::c", "crate::d"]) {
        assert_eq!(error.to_string(), "The `crate` keyword is only allowed as the first segment of a path");
        assert_eq!(Some(usize::from(error.range().start())), text.find(path));
    }
}

#[test]
fn unfinished_literals_do_not_validate_a_partial_body() {
    for text in [r#""abc\""#, r#"b"abc\""#, r#"c"abc\""#, r###"br##"é"#"###, r"b'\'"] {
        let parse = ast::Expr::parse(text, Edition::CURRENT);
        assert!(parse.has_parser_errors(), "{text:?}");
        let mut errors = Vec::new();
        crate::validation::validate(parse.root(), parse.extensions(), &mut errors);
        assert!(errors.is_empty(), "{text:?}: {errors:?}");
    }
}

#[test]
fn package_visibility_requires_extensions_and_an_unescaped_name() {
    use parser::Extensions;

    for (name, extensions, valid) in [
        ("pkg", Extensions::NONE, false),
        ("pkg", Extensions::UNIQ, true),
        ("pkg", Extensions::ALL_BLAZE, true),
        ("r#pkg", Extensions::ALL_BLAZE, false),
        ("foo", Extensions::ALL_BLAZE, false),
    ] {
        let text = format!("pub({name}) fn f() {{ pub({name}) struct S; }}");
        for parse in [
            SourceFile::parse_shared_with(text.as_str(), Edition::CURRENT, extensions),
            SourceFile::parse_outline_with(text.as_str(), Edition::CURRENT, extensions),
        ] {
            let errors = parse.errors_with_bodies();
            assert_eq!(errors.len(), if valid { 0 } else { 2 }, "{text} {extensions:?} {errors:?}");
            for error in errors {
                assert_eq!(error.to_string(), "incorrect visibility restriction");
            }
        }
    }
}

#[test]
fn doc_comment_on_literal_expr() {
    let parse = SourceFile::parse("fn f() { ///\n0..0; }", parser::Edition::CURRENT);
    assert!(parse.errors().is_empty());
}

fn test_data_dir() -> PathBuf {
    match repo_root() {
        Ok(root) => root.join("packages/syntax/test_data"),
        Err(error) => panic!("locating workspace root: {error}"),
    }
}

fn assert_errors_are_present(errors: &[SyntaxError], path: &Path) {
    assert!(!errors.is_empty(), "There should be errors in the file {:?}", path.display());
}

/// Calls callback `f` with input code and file paths for each `.rs` file in `test_data_dir`
/// subdirectories defined by `paths`.
///
/// If the content of the matching output file differs from the output of `f()`
/// the test will fail.
///
/// If there is no matching output file it will be created and filled with the
/// output of `f()`, but the test will fail.
fn dir_tests<F>(test_data_dir: &Path, paths: &[&str], outfile_extension: &str, f: F)
where
    F: Fn(&str, &Path) -> String,
{
    for (path, input_code) in collect_rust_files(test_data_dir, paths) {
        let actual = f(&input_code, &path);
        let path = path.with_extension(outfile_extension);
        expect_file![path].assert_eq(&actual)
    }
}

/// Collects all `.rs` files from `dir` subdirectories defined by `paths`.
fn collect_rust_files(root_dir: &Path, paths: &[&str]) -> Vec<(PathBuf, String)> {
    paths
        .iter()
        .flat_map(|path| {
            let path = root_dir.to_owned().join(path);
            rust_files_in_dir(&path).into_iter()
        })
        .map(|path| {
            let text = read_text(&path);
            (path, text)
        })
        .collect()
}

/// Collects paths to all `.rs` files from `dir` in a sorted `Vec<PathBuf>`.
fn rust_files_in_dir(dir: &Path) -> Vec<PathBuf> {
    let mut acc = Vec::new();
    let entries = match fs::read_dir(dir) {
        Ok(entries) => entries,
        Err(error) => panic!("opening {}: {error}", dir.display()),
    };
    for file in entries {
        let path = match file {
            Ok(file) => file.path(),
            Err(error) => panic!("reading {}: {error}", dir.display()),
        };
        if path.extension().unwrap_or_default() == "rs" {
            acc.push(path);
        }
    }
    acc.sort();
    acc
}

/// Read file and normalize newlines.
///
/// `rustc` seems to always normalize `\r\n` newlines to `\n`:
///
/// ```
/// let s = "
/// ";
/// assert_eq!(s.as_bytes(), &[10]);
/// ```
///
/// so this should always be correct.
fn read_text(path: &Path) -> String {
    fs::read_to_string(path)
        .unwrap_or_else(|_| panic!("File at {path:?} should be valid"))
        .replace("\r\n", "\n")
}

/// A warm exact list of a parse's errors is one allocation (the box) plus a clone of each
/// stored parser error's message, as `errors` makes; none for a parse without errors.
#[test]
fn exact_errors_allocate_only_their_box() {
    let text = "fn f() { let = ; } fn g( { } struct S { a: }";
    let parse = SourceFile::parse(text, Edition::CURRENT);
    let want = parse.errors();
    assert!(!want.is_empty());
    assert_eq!(parse.errors_exact().as_deref(), Some(&want[..]));
    let Ok(count) = u64::try_from(want.len()) else { panic!("error count exceeds u64") };
    blaze_alloc_count::assert_at_most(1 + count, "exact errors", || {
        core::hint::black_box(parse.errors_exact());
    });
    let clean = SourceFile::parse("fn f() {}", Edition::CURRENT);
    assert_eq!(clean.errors_exact(), None);
    blaze_alloc_count::assert_at_most(0, "no errors", || {
        core::hint::black_box(clean.errors_exact());
    });

    let outline = SourceFile::parse_outline(text, Edition::CURRENT);
    let want = outline.errors_with_bodies();
    assert_eq!(outline.errors_with_bodies_exact().as_deref(), Some(&want[..]));
    assert_eq!(outline.errors_exact().as_deref().unwrap_or_default(), &outline.errors()[..]);
}

/// How many error union types (`A | B`, `#![blaze::error_unions]`) a parse has.
fn union_types(parse: &crate::Parse<SourceFile>) -> usize {
    let root = parse.tree();
    root.syntax().descendants().filter(|it| it.kind() == crate::SyntaxKind::UNION_TYPE).count()
}

#[test]
fn union_types_parse_only_under_the_extension() {
    let text = "fn f(e: A | B) -> Result<(), A | io::Error | Vec<u8>> {\n\
        let x: (A | B, [C | D; 2]) = y;\n\
    }\n";
    let unions = crate::Extensions::ERROR_UNIONS;
    let on = SourceFile::parse_shared_with(text, Edition::CURRENT, unions);
    assert_eq!(on.errors(), Vec::<SyntaxError>::new());
    assert_eq!(union_types(&on), 4);
    let off = SourceFile::parse_shared_with(text, Edition::CURRENT, crate::Extensions::NONE);
    let today = SourceFile::parse_shared(text, Edition::CURRENT);
    assert_eq!(off, today, "no extension is today's parse");
    assert!(!off.errors().is_empty(), "without the extension `A | B` is no type");
    assert_eq!(union_types(&off), 0);
}

#[test]
fn a_program_without_unions_parses_the_same_under_the_extension() {
    // `|` after a type in every place the language has one: closures' parameters and return
    // types, casts, or-patterns, bit-or after a turbofish, `|=` and `||`.
    let text = "fn f(x: u8) -> u8 {\n\
        let g = |a: u8, b: Vec<u8>| -> u8 { a | b[0] };\n\
        let h = |a: u8| a as u8 | 1;\n\
        let y = x as u32 | 2 as u32;\n\
        let z = f::<u8>(x) | f::<u8>(x);\n\
        let mut w = x; w |= 1;\n\
        if let Some(_) | None = Some(x) {}\n\
        let k = || true || false;\n\
        x as u8 | g(1, vec![]) | h(2) | y as u8 | z | w\n\
    }\n";
    let off = SourceFile::parse_shared(text, Edition::CURRENT);
    assert_eq!(off.errors(), Vec::<SyntaxError>::new());
    let unions = crate::Extensions::ERROR_UNIONS;
    for outline in [false, true] {
        let on = match outline {
            false => SourceFile::parse_shared_with(text, Edition::CURRENT, unions),
            true => SourceFile::parse_outline_with(text, Edition::CURRENT, unions),
        };
        assert_eq!(format!("{:#?}", on.syntax_node()), format!("{:#?}", off.syntax_node()));
        assert_eq!(on.errors_with_bodies(), off.errors_with_bodies());
    }
}

/// Each extension is its own bit: one turns on its syntax and leaves the other's the error
/// it is in Rust, both turn on both, and none is today's parse.
#[test]
fn each_extension_turns_on_its_own_syntax_only() {
    use crate::Extensions;
    let uniq_text = "fn f(r: &uniq u32) {}\n";
    let union_text = "fn f(e: A | B) {}\n";
    let parse = |text: &str, extensions| {
        SourceFile::parse_shared_with(text, Edition::CURRENT, extensions)
    };
    let both = Extensions::UNIQ.with(Extensions::ERROR_UNIONS);
    for (extensions, uniq, unions) in [
        (Extensions::NONE, false, false),
        (Extensions::UNIQ, true, false),
        (Extensions::ERROR_UNIONS, false, true),
        (both, true, true),
    ] {
        let (r, e) = (parse(uniq_text, extensions), parse(union_text, extensions));
        assert_eq!(r.errors().is_empty(), uniq, "`&uniq T` under {extensions:?}");
        assert_eq!(e.errors().is_empty(), unions, "`A | B` under {extensions:?}");
        assert_eq!(union_types(&e), usize::from(unions), "{extensions:?}");
        assert_eq!((r.extensions(), e.extensions()), (extensions, extensions));
    }
    for text in [uniq_text, union_text] {
        let none = parse(text, Extensions::NONE);
        assert_eq!(none, SourceFile::parse_shared(text, Edition::CURRENT));
    }
}

#[test]
fn extensions_round_trip_their_bits_and_refuse_unknown_ones() {
    use crate::Extensions;
    let both = Extensions::UNIQ.with(Extensions::ERROR_UNIONS);
    for extensions in [Extensions::NONE, Extensions::UNIQ, Extensions::ERROR_UNIONS, both] {
        assert_eq!(Extensions::from_bits(extensions.bits()), Some(extensions));
    }
    assert!(Extensions::NONE.is_none() && !Extensions::UNIQ.is_none());
    assert!(both.uniq() && both.error_unions());
    assert!(Extensions::UNIQ.uniq() && !Extensions::UNIQ.error_unions());
    assert!(!Extensions::ERROR_UNIONS.uniq() && Extensions::ERROR_UNIONS.error_unions());
    assert_eq!(Extensions::from_bits(1 << Extensions::BITS), None);
    assert_eq!(Extensions::from_bits(0x80), None);
}

#[test]
fn an_outline_parses_its_lazy_bodies_under_its_extensions() {
    let text = "fn f() { let x: A | B = y; }\n";
    let unions = crate::Extensions::ERROR_UNIONS;
    let on = SourceFile::parse_outline_with(text, Edition::CURRENT, unions);
    assert_eq!(on.errors_with_bodies(), Vec::<SyntaxError>::new());
    assert_eq!(union_types(&on), 1);
    // ` | C` inserted after `B`.
    let after = "fn f() { let x: A | B | C = y; }\n";
    let reparsed = on.reparse_onto(TextRange::empty(TextSize::from(21)), after, Edition::CURRENT);
    assert_eq!(reparsed.extensions(), crate::Extensions::ERROR_UNIONS);
    assert_eq!(union_types(&reparsed), 1);
    assert_eq!(reparsed.errors_with_bodies(), Vec::<SyntaxError>::new());
}

/// Differential parity proof (Rule 4 & Rule 61): the direct `FlatTreeSink` (`parse_into_tree`)
/// produces 100% bit-identical `FlatTree`s (`PartialEq` compares words, big, kinds, marks, lazy,
/// source) and identical `SyntaxError`s to the legacy `Output` -> `intersperse_trivia_outline` ->
/// `SyntaxTreeBuilder` path, across tricky Rust syntax and real `crates/` Rust source files.
#[test]
fn direct_flat_tree_sink_matches_output_builder_bit_for_bit() {
    use parser::{OutlineStrStep, StrStep};
    use crate::SyntaxTreeBuilder;

    let reference = |text: &Text, edition: Edition, outline: bool| {
        let lexed = parser::LexedStr::new(edition, text);
        let input = lexed.to_input(edition);
        let output = match outline {
            true => parser::TopEntryPoint::SourceFile.parse_outline(&input),
            false => parser::TopEntryPoint::SourceFile.parse(&input),
        };
        let Ok(len) = TextSize::of(&**text) else { panic!("source exceeds TextSize") };
        let range = TextRange::up_to(len);
        let mut builder = SyntaxTreeBuilder::sourced_range(text.clone(), range);
        lexed.intersperse_trivia_outline(&output, &mut |step| match step {
            OutlineStrStep::Step(StrStep::Token { kind, text }) => builder.token(kind, text),
            OutlineStrStep::Step(StrStep::Enter { kind }) => builder.start_node(kind),
            OutlineStrStep::Step(StrStep::Exit) => builder.finish_node(),
            OutlineStrStep::Step(StrStep::Error { msg, pos }) => {
                let Ok(at) = TextSize::try_from(pos) else { panic!("invalid error offset {pos}") };
                builder.error(msg.to_owned(), at)
            }
            OutlineStrStep::Lazy { kind, text } => {
                let Ok(len) = TextSize::of(text) else { panic!("lazy body exceeds TextSize") };
                builder.lazy(kind, len)
            }
        });
        let (tree, mut errors) = builder.finish_raw(
            edition,
            parser::Extensions::NONE,
            crate::VerificationEnabled::Disabled,
        );
        errors.extend(crate::parsing::lexer_errors(&lexed, TextSize::new(0)));
        (tree, errors)
    };

    let cases: &[(&str, &str)] = &[
        (
            "tricky_syntax",
            r####"
//! inner doc comment
/// outer doc comment
pub union U { x: u64 }
macro_rules! m { ($x:expr) => { $x }; }
fn float_splits(t: ((i32, i32), i32)) -> i32 {
    let a = t.0.1;
    let b = t. 0. 1;
    let c = t.1e0;
    let hex = 0xDEAD_BEEF_0123_4567_89AB_CDEFu128;
    let raw = r###"embedded "quotes" "## not end"###;
    let err = fn bad(
    a + b + c
}
default impl T for S {
    unsafe fn f() {
        asm!("nop", options(nomem, nostack, preserves_flags, att_syntax));
    }
}
"####,
        ),
        ("syntax/src/parsing.rs", include_str!("parsing.rs")),
        ("syntax/src/parsing/reparsing.rs", include_str!("parsing/reparsing.rs")),
        ("syntax/src/syntax_node.rs", include_str!("syntax_node.rs")),
        ("syntax/src/lib.rs", include_str!("lib.rs")),
        ("syntax/src/view.rs", include_str!("view.rs")),
        ("syntax/src/validation.rs", include_str!("validation.rs")),
        ("syntax/src/ast/node_ext.rs", include_str!("ast/node_ext.rs")),
        ("syntax/src/ast/expr_ext.rs", include_str!("ast/expr_ext.rs")),
    ];

    for &(name, src) in cases {
        let text = Text::from(src);
        for edition in [Edition::Edition2015, Edition::CURRENT] {
            for outline in [false, true] {
                let (want_tree, want_errors) = reference(&text, edition, outline);
                let (got_tree, got_errors) = crate::parsing::parse_text(
                    &text,
                    edition,
                    parser::Extensions::NONE,
                    crate::VerificationEnabled::Disabled,
                    outline,
                );
                assert_eq!(
                    &**got_tree.flat(),
                    &want_tree,
                    "FlatTree mismatch on {name} ({edition:?}, outline={outline})"
                );
                assert_eq!(
                    got_errors,
                    want_errors,
                    "SyntaxError mismatch on {name} ({edition:?}, outline={outline})"
                );
            }
        }
    }
}

#[test]
fn verification_tokens_match_in_handles_views_and_lazy_bodies() {
    use crate::{
        Extensions, VerificationEnabled,
        view::{self, AstNode as _},
    };

    let text = "spec fn s() { 1 } proof fn p() { ghost let x = 1; ghost { x } proof { } }";
    let edition = Edition::CURRENT;
    let enabled = VerificationEnabled::Enabled;
    for parse in [
        SourceFile::parse_with_verification(text, edition, Extensions::NONE, enabled),
        SourceFile::parse_outline_with_verification(text, edition, Extensions::NONE, enabled),
    ] {
        assert_eq!(parse.verification(), enabled);
        assert_eq!(parse.clone().verification(), enabled);
        assert_eq!(parse.downgrade().upgrade().map(|it| it.verification()), Some(enabled));
        if parse.is_outline() {
            let tree = parse.syntax_tree().flat();
            assert_eq!(tree.lazies().count(), 2);
            assert!(tree.lazies().all(|at| !tree.is_parsed(at)));
        }
        let root = parse.syntax_node();
        let handles: Vec<(bool, bool)> = root
            .descendants()
            .filter_map(ast::Fn::cast)
            .map(|f| (f.spec_token().is_some(), f.proof_token().is_some()))
            .collect();
        let views: Vec<(bool, bool)> = parse
            .root()
            .descendants()
            .filter_map(view::Fn::cast)
            .map(|f| (f.spec_token().is_some(), f.proof_token().is_some()))
            .collect();
        assert_eq!(handles, [(true, false), (false, true)]);
        assert_eq!(views, handles);

        let blocks: Vec<(bool, bool)> = root
            .descendants()
            .filter_map(ast::BlockExpr::cast)
            .map(|b| (b.ghost_token().is_some(), b.proof_token().is_some()))
            .collect();
        let borrowed: Vec<(bool, bool)> = parse
            .root()
            .descendants()
            .filter_map(view::BlockExpr::cast)
            .map(|b| (b.ghost_token().is_some(), b.proof_token().is_some()))
            .collect();
        assert_eq!(blocks, [(false, false), (false, false), (true, false), (false, true)]);
        assert_eq!(borrowed, blocks);

        let Some(binding) = root.descendants().find_map(ast::LetStmt::cast) else {
            panic!("missing owned let statement")
        };
        let Some(view) = parse.root().descendants().find_map(view::LetStmt::cast) else {
            panic!("missing borrowed let statement")
        };
        let Some(owned) = binding.ghost_token() else { panic!("missing owned ghost token") };
        let Some(borrowed) = view.ghost_token() else { panic!("missing borrowed ghost token") };
        assert_eq!(owned.text_range(), borrowed.text_range());
        assert!(parse.errors_with_bodies().is_empty());
    }
}

#[test]
fn verification_qualifiers_on_free_and_associated_functions() {
    use crate::view::{self, AstNode as _};

    let text = r#"
        pub ghost fn g() {}
        spec fn s() {}
        proof fn p() {}
        trait Canonical {
            ghost fn encode(&self) -> u64;
            proof fn canonical_eq(a: Self, b: Self)
                requires(a == b) ensures(a.encode() == b.encode());
            spec fn legacy() {}
            proof fn default_law() {}
        }
        impl Canonical for u64 {
            ghost fn encode(&self) -> u64 { *self }
            proof fn canonical_eq(a: Self, b: Self) {}
            spec fn legacy() {}
        }
        fn ghost() {}
    "#;
    let ghost = (true, false, false);
    let spec = (false, true, false);
    let proof = (false, false, true);
    for parse in [
        SourceFile::parse(text, Edition::CURRENT),
        SourceFile::parse_outline(text, Edition::CURRENT),
    ] {
        assert!(parse.errors_with_bodies().is_empty());
        let handles: Vec<_> = parse
            .syntax_node()
            .descendants()
            .filter_map(ast::Fn::cast)
            .map(|f| {
                (f.ghost_token().is_some(), f.spec_token().is_some(), f.proof_token().is_some())
            })
            .collect();
        let views: Vec<_> = parse
            .root()
            .descendants()
            .filter_map(view::Fn::cast)
            .map(|f| {
                (f.ghost_token().is_some(), f.spec_token().is_some(), f.proof_token().is_some())
            })
            .collect();
        assert_eq!(handles, [
            ghost, spec, proof,
            ghost, proof, spec, proof,
            ghost, proof, spec,
            (false, false, false),
        ]);
        assert_eq!(views, handles);
    }
}

#[test]
fn only_the_first_verification_qualifier_is_a_function_token() {
    for (prefix, spec) in [("spec const proof", true), ("proof spec", false)] {
        let text = format!("{prefix} fn f() {{}}");
        let parse = SourceFile::parse(&text, Edition::CURRENT);
        assert!(parse.has_parser_errors());
        let Some(function) = parse.syntax_node().descendants().find_map(ast::Fn::cast) else {
            panic!("missing function in {text}")
        };
        assert_eq!(function.spec_token().is_some(), spec);
        assert_eq!(function.proof_token().is_some(), !spec);
    }
}

#[test]
fn verification_is_a_parse_choice_even_when_the_tree_is_identical() {
    use crate::{Extensions, SyntaxKind, VerificationEnabled};

    let edition = Edition::CURRENT;
    let enabled = VerificationEnabled::Enabled;
    let disabled = VerificationEnabled::Disabled;
    let text = "fn f() {}";
    let plain = SourceFile::parse(text, edition);
    assert_eq!(plain.verification(), disabled);
    assert_ne!(
        plain,
        SourceFile::parse_with_verification(text, edition, Extensions::NONE, enabled)
    );

    let file = SourceFile::parse_with_verification(
        "fn f() { let x = ghost { a: 1 }; }",
        edition,
        Extensions::NONE,
        disabled,
    );
    assert!(file.errors().is_empty());
    assert!(file.syntax_node().descendants().any(|node| node.kind() == SyntaxKind::RECORD_EXPR));
    for word in ["ghost", "proof"] {
        let expr = format!("{word} {{}}");
        let off = ast::Expr::parse(&expr, edition);
        let on = ast::Expr::parse_with_verification(&expr, edition, Extensions::NONE, enabled);
        assert!(off.errors().is_empty() && on.errors().is_empty());
        assert_eq!(off.syntax_node().kind(), SyntaxKind::RECORD_EXPR);
        assert_eq!(on.syntax_node().kind(), SyntaxKind::BLOCK_EXPR);
        assert_eq!(on.verification(), enabled);
    }
}

#[test]
fn verification_survives_incremental_body_edits() -> Result<(), core::num::TryFromIntError> {
    use crate::{Extensions, VerificationEnabled};

    let before = "proof fn f() { let x = 1; ghost { x } }";
    let at = TextSize::of("proof fn f() { let x = 1; ")?;
    let insert = "proof { ghost let y = x; } ";
    let after = "proof fn f() { let x = 1; proof { ghost let y = x; } ghost { x } }";
    let edition = Edition::CURRENT;
    let enabled = VerificationEnabled::Enabled;
    for outline in [false, true] {
        let parse = |text: &str| match outline {
            false => {
                SourceFile::parse_with_verification(text, edition, Extensions::ALL_BLAZE, enabled)
            }
            true => SourceFile::parse_outline_with_verification(
                text,
                edition,
                Extensions::ALL_BLAZE,
                enabled,
            ),
        };
        let old = parse(before);
        let Some(edited) = old.incremental_reparse(
            TextRange::empty(at),
            insert,
            &Text::from(after),
            edition,
        ) else {
            panic!("the enclosing function body can be reparsed alone")
        };
        assert_eq!(edited.verification(), enabled);
        assert_eq!(edited, parse(after));
        assert!(edited.errors_with_bodies().is_empty());
        let inner = TextSize::of("proof fn f() { let x = 1; proof { ghost let y = x; ")?;
        let expected = "proof fn f() { let x = 1; proof { ghost let y = x; ghost { y } } ghost { x } }";
        let Some(nested) = edited.incremental_reparse(
            TextRange::empty(inner),
            "ghost { y } ",
            &Text::from(expected),
            edition,
        ) else {
            panic!("editing inside a proof block can reparse the enclosing body")
        };
        assert_eq!(nested, parse(expected));
        assert!(nested.errors_with_bodies().is_empty());
        assert_eq!(
            nested.syntax_node().descendants().filter_map(ast::BlockExpr::cast)
                .filter(|block| block.ghost_token().is_some()).count(),
            2
        );
        assert!(
            edited
                .syntax_node()
                .descendants()
                .filter_map(ast::BlockExpr::cast)
                .any(|block| block.proof_token().is_some())
        );
    }
    Ok(())
}
