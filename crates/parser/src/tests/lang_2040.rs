//! Parser tests for Blaze 2040 Wave 1 syntax extensions:
//! - F1: `pure fn` and unified effect rows with `!` or `/`
//! - F2: Inline refinement types `T where <expr>`
//! - F3: Prefix partial-struct view borrows `&mut {pos} self, &{vel} other: &Body`
//! - F6: First-class `comptime fn` and `comptime` parameter qualifiers
//! - F7: Verified `machine Name { state ... }` items
//! - Rule 4 (`superset-of-rust`) backwards-compatibility for all contextual keywords.

use super::{clean, has_run, parse_lines};
use crate::{Edition, Extensions, LexedStr, OutlineStrStep, StrStep, SyntaxKind, TopEntryPoint};

pub(super) fn blaze_steps(text: &str, mut visit: impl FnMut(StrStep<'_>)) {
    let lexed = LexedStr::new(Edition::CURRENT, text);
    assert!(lexed.errors().next().is_none(), "{text}");
    let input = lexed.to_input(Edition::CURRENT);
    let output = TopEntryPoint::SourceFile.parse(input.tokens().with_extensions(Extensions::BLAZE_2027));
    assert!(lexed.intersperse_trivia(&output, &mut visit), "{text}");
}

pub(super) fn blaze_nodes(text: &str, mut visit: impl FnMut(&[SyntaxKind], SyntaxKind)) {
    let mut parents = Vec::new();
    blaze_steps(text, |step| match step {
        StrStep::Enter { kind } => {
            visit(&parents, kind);
            parents.push(kind);
        }
        StrStep::Exit => assert!(parents.pop().is_some(), "{text}"),
        StrStep::Error { msg, pos } => panic!("{text}: error at {pos}: {msg}"),
        StrStep::Token { .. } => {}
    });
    assert!(parents.is_empty(), "{text}");
}

#[test]
fn result_error_arguments_and_sibling_clauses() {
    use crate::SyntaxKind::{
        EFFECT_ROW, FN, GENERIC_ARG_LIST, INFER_TYPE, PATH, PATH_SEGMENT, PATH_TYPE, RET_TYPE,
        TYPE_ARG, UNION_TYPE, WHERE_CLAUSE,
    };

    let cases: &[(&str, SyntaxKind, &[SyntaxKind])] = &[
        ("Result<Config, _>", INFER_TYPE, &[]),
        ("core::result::Result<Config, _>", INFER_TYPE, &[]),
        ("std::result::Result<Config, _>", INFER_TYPE, &[]),
        ("bstd::Result<Config, _>", INFER_TYPE, &[]),
        ("Result<Config, _> / {io}", INFER_TYPE, &[EFFECT_ROW]),
        ("Result<Config, _> / {io} where Config: Copy", INFER_TYPE, &[EFFECT_ROW, WHERE_CLAUSE]),
        ("Result<Config, ErrA | ErrB>", UNION_TYPE, &[]),
    ];
    for &(signature, error, clauses) in cases {
        let mut args = Vec::new();
        let mut siblings = Vec::new();
        blaze_nodes(&format!("fn load() -> {signature} {{ read()? }}"), |parents, kind| {
            if parents.ends_with(&[FN, RET_TYPE, PATH_TYPE, PATH, PATH_SEGMENT, GENERIC_ARG_LIST, TYPE_ARG]) {
                args.push(kind);
            }
            if matches!(kind, EFFECT_ROW | WHERE_CLAUSE) {
                assert_eq!(parents.last(), Some(&FN), "{signature}");
                siblings.push(kind);
            }
        });
        assert_eq!(args, [PATH_TYPE, error], "{signature}");
        assert_eq!(siblings, clauses, "{signature}");
    }
}

pub(super) fn blaze_lines(text: &str) -> Vec<String> {
    let mut lines = Vec::new();
    blaze_steps(text, |step| match step {
        StrStep::Enter { kind } => lines.push(format!("{kind:?}")),
        StrStep::Token { kind, text } => lines.push(format!("{kind:?} {text:?}")),
        StrStep::Error { msg, pos } => panic!("{text}: error at {pos}: {msg}"),
        StrStep::Exit => {}
    });
    lines
}

#[test]
fn unsafe_scopes_are_direct_function_and_block_children() {
    use crate::SyntaxKind::{BLOCK_EXPR, FN, IDENT};
    let mut names = Vec::new();
    let mut parents = Vec::new();
    blaze_steps(
        "unsafe(ffi) fn call() { unsafe(bounds | ptr) {} unsafe(ptr, ffi) {} }",
        |step| match step {
            StrStep::Enter { kind } => parents.push(kind),
            StrStep::Exit => assert!(parents.pop().is_some()),
            StrStep::Token { kind: IDENT, text } if matches!(parents.last(), Some(&FN) | Some(&BLOCK_EXPR)) => {
                names.push((parents.last().copied(), text.to_owned()));
            }
            StrStep::Token { .. } => {}
            StrStep::Error { msg, pos } => panic!("{pos}: {msg}"),
        },
    );
    assert_eq!(names, [
        (Some(FN), "ffi".to_owned()),
        (Some(BLOCK_EXPR), "bounds".to_owned()),
        (Some(BLOCK_EXPR), "ptr".to_owned()),
        (Some(BLOCK_EXPR), "ptr".to_owned()),
        (Some(BLOCK_EXPR), "ffi".to_owned()),
    ]);
    for src in [
        "unsafe trait T {} unsafe impl T for S {}",
        "unsafe extern \"C\" { fn foreign(); }",
        "unsafe fn f(p: unsafe fn()) { unsafe { p(); } }",
        "pure unsafe(ffi) fn f() {}",
        "fn f() { unsafe(ffi) fn nested() {} let x = unsafe(ptr) { 1 }; }",
    ] {
        blaze_nodes(src, |_, _| {});
    }
    for src in [
        "unsafe() fn f() {}",
        "fn f() { unsafe() {} }",
        "fn f() { unsafe(ptr || ffi) {} }",
        "unsafe(ptr,,ffi) fn f() {}",
        "unsafe(ptr fn f() {}",
        "fn f() { unsafe(ptr {} }",
    ] {
        let mut rejected = false;
        blaze_steps(src, |step| rejected |= matches!(step, StrStep::Error { .. }));
        assert!(rejected, "{src}");
    }
}

#[test]
fn rust_return_type_macros_keep_their_braces() {
    for src in [
        "fn g() -> m! {}",
        "fn g() -> m! {} { 0 }",
        "trait T { fn g() -> m! {}; }",
        "type F = fn() -> m! {};",
        "fn g() -> m! { u8 } { 0 }",
    ] {
        let (tree, errors) = parse_lines(src, Edition::CURRENT);
        // The first signature has no function body after its macro type.
        assert!(src == "fn g() -> m! {}" || errors.is_empty(), "{src}: {errors:?}");
        assert_eq!(tree.iter().filter(|it| *it == "MACRO_TYPE").count(), 1, "{src}");
        assert!(!tree.iter().any(|it| it == "EFFECT_ROW"), "{src}");
    }
}

#[test]
fn blaze_return_rows_require_spacing_and_a_complete_row() {
    for src in [
        "fn g() -> m!{} { 0 }",
        "fn g() -> m! { , , | | } { 0 }",
        "fn g() -> m! { a b c } { 0 }",
        "fn g() -> m! { A ..E } { 0 }",
        "fn g() -> m! { A | E, B } { 0 }",
    ] {
        let tree = blaze_lines(src);
        assert!(tree.iter().any(|it| it == "MACRO_TYPE"), "{src}");
        assert!(!tree.iter().any(|it| it == "EFFECT_ROW"), "{src}");
    }
    for row in ["Alloc, Fs", "Alloc,", "| E", "| E,", "..E", "..E,", "Alloc | E,", "Alloc, ..E", "Alloc, ..E,"] {
        let tree = blaze_lines(&format!("fn g() -> u32 ! {{ {row} }} {{ 0 }}"));
        assert!(tree.iter().any(|it| it == "PATH_TYPE"), "{row}");
        assert!(tree.iter().any(|it| it == "EFFECT_ROW"), "{row}");
    }
}

#[test]
fn slash_after_cast_or_signature() {
    use crate::SyntaxKind::{BIN_EXPR, CAST_EXPR, EFFECT_ROW, FN, FN_PTR_TYPE, PATH_EXPR, SLASH};

    for extensions in [Extensions::NONE, Extensions::ALL_BLAZE] {
        let cases = [
            ("fn f(x: usize, y: usize) { let _ = x as fn() -> i32 / y; }", None, true),
            ("fn f() { let _ = x as &fn() -> i32 / y; }", None, true),
            ("fn f() { let _ = x as *const fn() -> i32 / y; }", None, true),
            (
                "fn f() { let _ = x as *const [u8; { type F = fn() / {}; 1 }] / y; }",
                Some(FN_PTR_TYPE),
                true,
            ),
            ("fn f() { let _ = x as (fn() -> i32 / e) / y; }", Some(FN_PTR_TYPE), true),
            ("fn f() { let _ = x as Box<fn() -> i32 / e> / y; }", Some(FN_PTR_TYPE), true),
            (
                "fn f() { let _ = x as unsafe<T = fn() / e> fn() / y; }",
                Some(FN_PTR_TYPE),
                true,
            ),
            (
                "fn f() { let _ = x as <fn() -> i32 / e as Trait>::Output / y; }",
                Some(FN_PTR_TYPE),
                true,
            ),
            ("type F = fn() -> i32 / e;", Some(FN_PTR_TYPE), false),
            ("fn f<T>() where T: Copy / e {}", Some(FN), false),
        ];
        let record = extensions.records().then_some((
            "fn f() { let _ = x as { f: fn() -> i32 / e } / y; }",
            Some(FN_PTR_TYPE),
            true,
        ));
        for (source, row_parent, division) in cases.into_iter().chain(record) {
            let lexed = LexedStr::new(Edition::CURRENT, source);
            assert!(lexed.errors().next().is_none(), "{source}");
            let input = lexed.to_input(Edition::CURRENT);
            let output = TopEntryPoint::SourceFile.parse(input.tokens().with_extensions(extensions));
            let mut stack = Vec::new();
            let mut rows = Vec::new();
            let mut binary_children = Vec::new();
            lexed.intersperse_trivia(&output, &mut |step| match step {
                StrStep::Enter { kind } => {
                    if let (EFFECT_ROW, Some(&parent)) = (kind, stack.last()) {
                        rows.push(parent);
                    }
                    if stack.last() == Some(&BIN_EXPR) {
                        binary_children.push(kind);
                    }
                    stack.push(kind);
                }
                StrStep::Token { kind, .. } => {
                    if stack.last() == Some(&BIN_EXPR) && !kind.is_trivia() {
                        binary_children.push(kind);
                    }
                }
                StrStep::Exit => {
                    let _ = stack.pop();
                }
                StrStep::Error { msg, pos } => panic!("{source}: error at {pos}: {msg}"),
            });
            assert_eq!(rows, row_parent.as_slice(), "{source}");
            if division {
                assert_eq!(binary_children, [CAST_EXPR, SLASH, PATH_EXPR], "{source}");
            }
        }
    }
}

#[test]
fn effect_row_tail_must_be_last() {
    for row in ["..e, ..f", "..e, diverge", "| e, diverge", "diverge | e, ..f"] {
        let source = format!("fn f() / {{ {row} }} {{}}");
        let (_, errors) = parse_lines(&source, Edition::CURRENT);
        assert!(!errors.is_empty(), "{source}");
    }
}

#[test]
fn closure_bangs_only_start_effect_rows_after_return_types() {
    for row in ["! {diverge}", "! E", "/ {diverge}", "/ e"] {
        let tree = blaze_lines(&format!("fn f() {{ let _ = |x| -> i32 {row} {{ x }}; }}"));
        assert_eq!(tree.iter().filter(|it| *it == "EFFECT_ROW").count(), 1, "{row}");
        assert!(!tree.iter().any(|it| it == "PREFIX_EXPR"), "{row}");
    }
    for body in ["!x", "! { x }"] {
        let tree = blaze_lines(&format!("fn f() {{ let _ = |x| {body}; }}"));
        assert!(has_run(&tree, &["PREFIX_EXPR", "BANG \"!\""]), "{body}");
        assert!(!tree.iter().any(|it| it == "EFFECT_ROW"), "{body}");
    }
}

#[test]
fn f1_pure_fn_and_effect_rows() {
    let pure_fn = clean("pub pure fn add(a: u32, b: u32) -> u32 { a + b }");
    assert!(has_run(&pure_fn, &["PURE_KW \"pure\"", "WHITESPACE \" \"", "FN_KW \"fn\""]), "{pure_fn:#?}");

    let ordered = clean("pub const pure fn a() -> u32 { 1 } pub pure const fn b() -> u32 { 2 }");
    assert_eq!(ordered.iter().filter(|it| *it == "PURE_KW \"pure\"").count(), 2, "{ordered:#?}");

    let eff_fn = clean("fn read_file(p: &str) -> Vec<u8> ! {Alloc, Fs, Net, Panic} { Vec::new() }");
    assert_eq!(eff_fn.iter().filter(|it| *it == "EFFECT_ROW").count(), 1, "{eff_fn:#?}");
    assert!(has_run(&eff_fn, &["EFFECT_ROW", "BANG \"!\""]), "{eff_fn:#?}");

    let no_ret = clean("fn log(msg: &str) ! {Fs} {}");
    assert_eq!(no_ret.iter().filter(|it| *it == "EFFECT_ROW").count(), 1, "{no_ret:#?}");
    assert!(!no_ret.iter().any(|it| it == "RET_TYPE"), "{no_ret:#?}");

    let empty_eff = blaze_lines("fn pure_by_row() -> u32 ! {} { 0 }");
    assert_eq!(empty_eff.iter().filter(|it| *it == "EFFECT_ROW").count(), 1, "{empty_eff:#?}");

    let poly = clean("fn map<E>(f: fn(u32) -> u32 ! E) -> u32 ! E { f(1) }");
    assert_eq!(poly.iter().filter(|it| *it == "EFFECT_ROW").count(), 2, "{poly:#?}");

    let open = blaze_lines("fn open<E>() -> u32 ! {Alloc | E} { 0 }");
    assert_eq!(open.iter().filter(|it| *it == "EFFECT_ROW").count(), 1, "{open:#?}");

    let fn_ptrs = blaze_lines(
        "type A = pure fn(u32) -> u32; \
         type B = fn(u32) -> u32 ! {Alloc, Panic}; \
         type C<E> = for<'a> pure fn(&'a u8) -> u8 ! E; \
         type D = fn() ! {Fs};"
    );
    assert_eq!(fn_ptrs.iter().filter(|it| *it == "FN_PTR_TYPE").count(), 4, "{fn_ptrs:#?}");
    assert_eq!(fn_ptrs.iter().filter(|it| *it == "PURE_KW \"pure\"").count(), 2, "{fn_ptrs:#?}");
    assert_eq!(fn_ptrs.iter().filter(|it| *it == "EFFECT_ROW").count(), 3, "{fn_ptrs:#?}");

    // Outline lexing must never mistake `! {Alloc}` for a lazy fn body, while keeping `-> ! { loop {} }`.
    for src in [
        "pub pure fn a() -> u32 { 1 }",
        "pub comptime fn b() -> usize { 8 }",
        "comptime fn Pair(T: type, U: type) -> type { T }",
        "fn c() -> u32 ! {Alloc, Fs} { let x = 1; x }",
        "fn d() ! {Panic} { panic!() }",
        "fn e() -> ! { loop {} }",
        "fn f() -> u32 / {diverge} { let x = 1; x }",
        "fn g() / {} {}",
        "fn h() / e {}",
        "fn i() / {diverge, ..e} {}",
    ] {
        let outline = LexedStr::new_outline(Edition::CURRENT, src);
        let input = outline.to_input(Edition::CURRENT);
        let out = TopEntryPoint::SourceFile.parse_outline(input.tokens().with_extensions(Extensions::BLAZE_2027));
        let mut errs: Vec<String> = Vec::new();
        outline.intersperse_trivia_outline(&out, &mut |step| {
            if let OutlineStrStep::Step(StrStep::Error { msg, .. }) = step {
                errs.push(msg.to_owned());
            }
        });
        assert!(errs.is_empty(), "outline parse failed for `{src}`: {errs:?}");
    }
}

#[test]
fn const_set_reference_chain_preserves_each_prefix() {
    let depth = 16_384;
    let tree = blaze_lines(&format!("type A = u8 is in {}[1];", "&".repeat(depth)));
    assert_eq!(tree.iter().filter(|it| *it == "REF_EXPR").count(), depth);
    assert!(has_run(&tree, &["CONST_ARG", "REF_EXPR", "AMP \"&\"", "REF_EXPR"]));
    assert!(has_run(&tree, &["REF_EXPR", "AMP \"&\"", "ARRAY_EXPR"]));
}

#[test]
fn generic_path_arguments_keep_bare_refinements() {
    let tree = blaze_lines("type A = Option<u8 is 0..10>; type B = Result<ns::T is in SET, A | B>;");
    assert_eq!(tree.iter().filter(|it| *it == "PATTERN_TYPE").count(), 2);
    assert!(has_run(&tree, &["TYPE_ARG", "PATTERN_TYPE", "PATH_TYPE"]));
    assert!(has_run(&tree, &["TYPE_ARG", "UNION_TYPE", "PATH_TYPE"]));
}

#[test]
fn generic_refinement_predicates_leave_angle_closers() {
    for src in [
        "type A = Option<u8 is where self != 0>;",
        "type A = Option<Option<u8 is where (self > 0)>>;",
        "type A = Foo<Item = &u8 is where self != 0>;",
        "type A = u8 is where self > 0;",
    ] {
        let tree = blaze_lines(src);
        assert_eq!(tree.iter().filter(|it| *it == "PATTERN_TYPE").count(), 1, "{src}");
        assert_eq!(tree.iter().filter(|it| *it == "BIN_EXPR").count(), 1, "{src}");
    }
}

#[test]
fn alias_predicates_and_generic_bounds_have_distinct_parents() {
    use SyntaxKind::{PATTERN_TYPE, REFINED_TYPE, TYPE_ALIAS, WHERE_CLAUSE};
    for (src, expected) in [
        ("type Positive = i32 where self > 0;", REFINED_TYPE),
        ("type Enabled = bool where !p;", REFINED_TYPE),
        ("type Port = u16 where 1 <= p;", REFINED_TYPE),
        ("type Alias<T> = T where <T as Tr>::Item: Copy;", WHERE_CLAUSE),
        ("type Port = u16 where p >= 1;", REFINED_TYPE),
        ("type Port = u16 where |p| p >= 1;", REFINED_TYPE),
        ("type Port = u16 where p < 1024;", REFINED_TYPE),
        ("type Port = u16 is where p >= 1;", PATTERN_TYPE),
        ("type Port = u16 is 1..=65535;", PATTERN_TYPE),
        ("type Positive = (u32) is 1..;", PATTERN_TYPE),
        ("type Positive = u32 is 1..;", PATTERN_TYPE),
        ("type Alias<T> = T where T: Copy;", WHERE_CLAUSE),
        ("type Alias<'a, T> = &'a T where T: 'a;", WHERE_CLAUSE),
        ("type Alias<T> = T where for<'a> T: Trait<'a>;", WHERE_CLAUSE),
        ("type Alias<T> = T where [u8; N]: Sized;", WHERE_CLAUSE),
        ("type Alias<T> = T where ns::Pair<T, T>: Copy;", WHERE_CLAUSE),
        ("type Alias<T> where T: Copy = T;", WHERE_CLAUSE),
    ] {
        let mut nodes = Vec::new();
        blaze_nodes(src, |parents, kind| {
            if matches!(kind, PATTERN_TYPE | REFINED_TYPE | WHERE_CLAUSE) {
                assert_eq!(parents.last(), Some(&TYPE_ALIAS), "{src}");
                nodes.push(kind);
            }
        });
        assert_eq!(nodes, [expected], "{src}");
    }
}

#[test]
fn value_unions_preserve_singletons_and_const_arguments() {
    let tree = blaze_lines(
        "fn f(x: A | B) -> C | D { let y: i32 | String = x; y } \
         struct S { v: A | B } enum E { V(1 | -2), W { f: A | B } } \
         type U = A | B | C; type V = Vec<A | B>; type N = (A | B) | C; \
         type M = A | 1; type L = Vec<\"a\" | \"b\">; type K = Pair<1, -2>;",
    );
    assert_eq!(tree.iter().filter(|it| *it == "UNION_TYPE").count(), 12);
    assert_eq!(tree.iter().filter(|it| *it == "PATTERN_TYPE").count(), 5);
    assert_eq!(tree.iter().filter(|it| *it == "CONST_ARG").count(), 2);
    assert!(has_run(&tree, &["TYPE_ARG", "UNION_TYPE", "PATTERN_TYPE", "LITERAL_PAT"]));
}

#[test]
fn f2_inline_refinement_types() {
    let param_ref = clean("fn get(i: usize where i < len, len: usize) -> u8 { 0 }");
    assert_eq!(param_ref.iter().filter(|it| *it == "SPEC_CLAUSE").count(), 1, "{param_ref:#?}");

    let paren_and_fields = clean(
        "fn ret_refined(n: usize) -> (usize where self < n) { 0 } \
         struct Bounded { idx: usize where idx < 100, val: u8 } \
         struct Pos(u32 where self > 0); \
         type Pair = (u32 where self > 0, u32 where self < 10);"
    );
    assert_eq!(
        paren_and_fields.iter().filter(|it| *it == "REFINED_TYPE").count(),
        5,
        "{paren_and_fields:#?}"
    );

    // Generic `where` trait-bound clauses remain 100% unaffected.
    let vanilla = clean(
        "fn f<T>(x: T) where T: Clone {} \
         fn g<T>(x: T) -> T where T: Copy { x } \
         type Alias<T> = T where T: Copy; \
         struct Tup<T>(T) where T: Clone;"
    );
    assert_eq!(vanilla.iter().filter(|it| *it == "WHERE_CLAUSE").count(), 4, "{vanilla:#?}");
    assert!(!vanilla.iter().any(|it| it == "REFINED_TYPE"), "{vanilla:#?}");
    assert!(!vanilla.iter().any(|it| it == "SPEC_CLAUSE"), "{vanilla:#?}");
}

#[test]
fn f3_prefix_partial_struct_view_borrows() {
    let tree = clean(
        "impl Body { \
            fn step(&mut {pos} self, &{vel} other: &Body) {} \
            fn read<'a>(&'a {pos, vel} self, x: &'a mut {pos} Body) {} \
            fn mixed(&{pos, mut vel} self, y: &{.. - cached} Body) {} \
            fn postfix(&self.{pos, mut vel}, z: &Body.{vel}) {} \
         }"
    );
    assert_eq!(tree.iter().filter(|it| *it == "SELF_PARAM").count(), 4, "{tree:#?}");
    assert!(has_run(&tree, &["SELF_PARAM", "AMP \"&\"", "MUT_KW \"mut\"", "WHITESPACE \" \"", "L_CURLY \"{\""]), "{tree:#?}");
}

#[test]
fn f6_comptime_fns_and_params() {
    let tree = clean(
        "comptime fn layout_of(comptime T: Type) -> usize { 0 } \
         pub pure comptime fn align_of(comptime T: Type) -> usize { 8 } \
         fn serialize(comptime T: Type, val: &T) {} \
         type CtCb = fn(comptime T: Type, x: u32) -> usize;"
    );
    assert_eq!(tree.iter().filter(|it| *it == "COMPTIME_KW \"comptime\"").count(), 6, "{tree:#?}");
    assert!(has_run(&tree, &["COMPTIME_KW \"comptime\"", "WHITESPACE \" \"", "FN_KW \"fn\""]), "{tree:#?}");
}

#[test]
fn comptime_metatype_is_a_path_in_parameters_and_returns() {
    let tree = clean(
        "comptime fn Pair(T: type, U: type) -> type { T } \
         comptime fn id(comptime T: type) -> type { T }",
    );
    let atom = ["PATH_TYPE", "PATH", "PATH_SEGMENT", "NAME_REF", "IDENT \"type\""];
    assert_eq!(tree.windows(atom.len()).filter(|w| has_run(w, &atom)).count(), 5);
    assert_eq!(tree.iter().filter(|it| *it == "COMPTIME_KW \"comptime\"").count(), 3);
    assert_eq!(tree.iter().filter(|it| *it == "RET_TYPE").count(), 2);

    let nested = blaze_lines(
        "type F = Option<comptime fn(type, Option<type>) -> type>; type R = type | Error;",
    );
    assert!(has_run(&nested, &["FN_PTR_TYPE", "COMPTIME_KW \"comptime\""]));
    assert_eq!(nested.iter().filter(|it| *it == "IDENT \"type\"").count(), 4);
    assert!(has_run(&nested, &["UNION_TYPE", "PATH_TYPE", "PATH"]));

    for suffix in ["using alloc: Alloc", "ensures ::flags::OK", "requires <S as T>::OK"] {
        let tree = clean(&format!("comptime fn f() -> type {suffix} {{ T }}"));
        assert!(has_run(&tree, &atom), "{tree:#?}");
    }
}

#[test]
fn incomplete_signature_leaves_the_next_alias_intact() {
    for src in [
        "fn f() ->\n type Foo = u32;",
        "fn f() ->\n type using = u32;",
        "fn f() ->\n type requires<T> = T;",
        "fn f<T>() where T: Trait,\n type Foo = u32;",
    ] {
        let (tree, errors) = parse_lines(src, Edition::CURRENT);
        assert!(!errors.is_empty(), "{src}");
        assert!(has_run(&tree, &["TYPE_ALIAS", "TYPE_KW \"type\""]), "{tree:#?}");
        assert!(!tree.iter().any(|it| it == "IDENT \"type\""));
    }
}

#[test]
fn chained_pipe_match_uses_the_entire_pipeline_as_scrutinee() {
    let tree = clean("fn f() { x |> f(1) |> g(2, _) |> match { 0 => a, _ => b } }");
    assert!(has_run(&tree, &["MATCH_EXPR", "BIN_EXPR", "BIN_EXPR", "PATH_EXPR"]));
    assert_eq!(tree.iter().filter(|it| *it == "PIPE_GT \"|>\"").count(), 3);
    assert_eq!(tree.iter().filter(|it| *it == "UNDERSCORE_EXPR").count(), 1);
    assert_eq!(tree.iter().filter(|it| *it == "MATCH_ARM").count(), 2);
}

#[test]
fn postfix_match_after_await_and_try() {
    let tree = clean("async fn f() { x.await?.match { Some(v) => v, None => 0 } }");
    assert!(has_run(&tree, &["MATCH_EXPR", "TRY_EXPR", "AWAIT_EXPR", "PATH_EXPR"]));
    assert!(has_run(&tree, &["DOT \".\"", "MATCH_KW \"match\""]));
    assert_eq!(tree.iter().filter(|it| *it == "MATCH_ARM").count(), 2);
}

#[test]
fn f7_verified_machine_items() {
    let tree = clean(
        "pub machine Conn { \
            #[entry] \
            state Idle { \
                on Connect => Open, \
                on Abort => Closed, \
            } \
            state Open(fd: u32) { \
                #[cancel] \
                on Close if ready => Closed { cleanup(); } \
                on Send -> Open, \
            } \
            state Closed; \
            fn helper(&self) {} \
         }"
    );
    assert_eq!(tree.iter().filter(|it| *it == "MACHINE_DEF").count(), 1, "{tree:#?}");
    assert_eq!(tree.iter().filter(|it| *it == "MACHINE_STATE").count(), 3, "{tree:#?}");
    assert_eq!(tree.iter().filter(|it| *it == "MACHINE_TRANSITION").count(), 4, "{tree:#?}");
    assert!(has_run(&tree, &["MACHINE_KW \"machine\""]), "{tree:#?}");
    assert!(has_run(&tree, &["STATE_KW \"state\""]), "{tree:#?}");
    assert!(has_run(&tree, &["ON_KW \"on\""]), "{tree:#?}");
}

#[test]
fn rule4_contextual_keywords_remain_ordinary_idents() {
    let tree = clean(
        "struct pure; \
         struct comptime; \
         struct machine; \
         struct state; \
         struct on; \
         const pure: u32 = 1; \
         const comptime: u32 = 2; \
         fn pure(comptime: u32, machine: u32, state: u32, on: u32) -> pure { \
             let pure = 1; \
             let comptime = 2; \
             let machine = 3; \
             let state = 4; \
             let on = 5; \
             let _ = pure + comptime + machine + state + on; \
             pure!(); \
             comptime!(); \
             machine!(); \
             pure::x!(); \
             comptime::x!(); \
             machine::x!(); \
             pure \
         } \
         fn comptime() {} \
         fn machine() {} \
         fn f<T>(x: T) where T: Copy {} \
         type F = fn(pure, comptime, machine);"
    );
    for forbidden in [
        "PURE_KW \"pure\"",
        "COMPTIME_KW \"comptime\"",
        "MACHINE_KW \"machine\"",
        "STATE_KW \"state\"",
        "ON_KW \"on\"",
        "EFFECT_ROW",
        "REFINED_TYPE",
        "MACHINE_DEF",
        "MACHINE_STATE",
        "MACHINE_TRANSITION",
    ] {
        assert!(!tree.iter().any(|it| it == forbidden), "unexpected {forbidden} in plain Rust:\n{tree:#?}");
    }
}
