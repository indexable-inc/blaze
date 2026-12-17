//! blaze's `#![feature(blaze_comptime)]` syntax (`docs/plan/design/comptime.md`): `for const`,
//! `x.[f]`, bounded `for<F: ..>` binders in where clauses and `const static { .. }` blocks. The parser takes them in every
//! crate; hir-def lowering refuses them without the feature.

use super::{clean, has_run, parse_lines};
use crate::{BlazeEdition, Edition, Extensions, LexedStr, StrStep, Tokens, TopEntryPoint};

fn parse_with_extensions(text: &str, edition: Edition, extensions: Extensions) -> (Vec<String>, Vec<String>) {
    let lexed = LexedStr::new(edition, text);
    let input = lexed.to_input(edition);
    let tokens = Tokens::from(&input).with_extensions(extensions);
    let output = TopEntryPoint::SourceFile.parse(tokens);
    let mut tree = Vec::new();
    let mut errors = Vec::new();
    lexed.intersperse_trivia(&output, &mut |step| match step {
        StrStep::Enter { kind } => tree.push(format!("{kind:?}")),
        StrStep::Token { kind, text } => tree.push(format!("{kind:?} {text:?}")),
        StrStep::Error { msg, .. } => errors.push(msg.to_owned()),
        StrStep::Exit => {}
    });
    (tree, errors)
}

/// The tree of `text` without the tokens of `drop`, which are each one token and one space.
fn without(tree: &[String], drop: &[&str]) -> Vec<String> {
    tree.iter().filter(|it| !drop.contains(&it.as_str())).cloned().collect()
}

#[test]
fn for_const_is_a_for_expr_with_a_const_token() {
    let comptime = clean("fn f() { 'a: for const f in fields_of::<T>() { g(f); } }");
    let plain = clean("fn f() { 'a: for f in fields_of::<T>() { g(f); } }");
    assert!(
        has_run(&comptime, &["FOR_KW \"for\"", "WHITESPACE \" \"", "CONST_KW \"const\""]),
        "{comptime:#?}"
    );
    // Apart from `const` and its space, the same tree as the plain loop's.
    let stripped: Vec<_> = comptime
        .iter()
        .enumerate()
        .filter(|(i, it)| {
            *it != "CONST_KW \"const\""
                && !(*it == "WHITESPACE \" \""
                    && comptime.get(i + 1).is_some_and(|n| n == "CONST_KW \"const\""))
        })
        .map(|(_, it)| it.clone())
        .collect();
    assert_eq!(stripped, plain);
}

#[test]
fn a_reflected_field_is_an_index_expr_with_a_dot() {
    let comptime = clean("fn f() { x.[f] = y.0.[g]; }");
    let plain = clean("fn f() { x[f] = y.0[g]; }");
    assert!(has_run(&comptime, &["INDEX_EXPR", "PATH_EXPR"]), "{comptime:#?}");
    assert!(has_run(&comptime, &["DOT \".\"", "L_BRACK \"[\""]), "{comptime:#?}");
    // `y.0.[g]`: the float `0.` is split, its `.` the index's.
    assert_eq!(comptime.iter().filter(|it| *it == "DOT \".\"").count(), 3, "{comptime:#?}");
    assert_eq!(comptime.iter().filter(|it| *it == "INDEX_EXPR").count(), 2, "{comptime:#?}");
    assert_eq!(without(&comptime, &["DOT \".\""]), without(&plain, &["DOT \".\""]));
}

#[test]
fn a_reflected_field_chains_as_a_postfix() {
    let tree = clean("fn f() { value.[f].hash(state); &mut x.[f]; x.[f].[g]; }");
    assert!(tree.iter().filter(|it| *it == "INDEX_EXPR").count() == 4, "{tree:#?}");
    assert!(has_run(&tree, &["METHOD_CALL_EXPR", "INDEX_EXPR"]), "{tree:#?}");
}

#[test]
fn a_where_clause_binder_takes_bounded_type_params() {
    let tree = clean(
        "fn f<T>() where for<F: Field<T>> F::Type: Hash + Eq, for<V: Variant<T>, F: Field<V>> F::Type: Debug {}",
    );
    assert!(
        has_run(
            &tree,
            &[
                "WHERE_PRED",
                "FOR_BINDER",
                "FOR_KW \"for\"",
                "GENERIC_PARAM_LIST",
                "L_ANGLE \"<\"",
                "TYPE_PARAM"
            ]
        ),
        "{tree:#?}"
    );
    // `fn f<T>`'s own `T`, then the binders' `F`, `V` and `F`, in source order; the `T` and `V`
    // in `Field<T>`, `Variant<T>` and `Field<V>` are arguments, not params.
    let params: Vec<&str> = tree
        .windows(3)
        .filter(|it| it[0] == "TYPE_PARAM" && it[1] == "NAME")
        .filter_map(|it| it[2].strip_prefix("IDENT \"")?.strip_suffix('"'))
        .collect();
    assert_eq!(params, ["T", "F", "V", "F"], "{tree:#?}");
    assert_eq!(tree.iter().filter(|it| *it == "TYPE_PARAM").count(), 4, "{tree:#?}");
    assert_eq!(tree.iter().filter(|it| *it == "FOR_BINDER").count(), 2, "{tree:#?}");
}

/// Code without the extension parses as before: no `const` taken after `for` unless written,
/// no `.` taken before an index, and the near misses stay errors.
#[test]
fn code_without_the_extension_parses_as_before() {
    for text in
        ["fn f() { for x in [] {} }", "fn f() { x[1][2]; x.0[1]; }", "fn f() { for<'a> || (); }"]
    {
        let tree = clean(text);
        assert!(!tree.iter().any(|it| it == "CONST_KW \"const\""), "{text}: {tree:#?}");
        assert!(!has_run(&tree, &["DOT \".\"", "L_BRACK \"[\""]), "{text}: {tree:#?}");
    }
    let (_, errors) = parse_lines("fn f() { x.; }", Edition::CURRENT);
    assert!(!errors.is_empty(), "a `.` with nothing after it is still an error");
    let (_, errors) = parse_lines("fn f() { for const in x {} }", Edition::CURRENT);
    assert!(!errors.is_empty(), "`for const` still needs a pattern");
}

#[test]
fn const_static_is_a_block_expr_with_a_const_and_a_static_token() {
    let comptime = clean("fn f() { let x = const static { g() }; const static { h(); } }");
    let plain = clean("fn f() { let x = const { g() }; const { h(); } }");
    let run = ["BLOCK_EXPR", "CONST_KW \"const\"", "WHITESPACE \" \"", "STATIC_KW \"static\""];
    assert!(has_run(&comptime, &run), "{comptime:#?}");
    // In statement position too: a block, no item.
    assert_eq!(comptime.iter().filter(|it| *it == "BLOCK_EXPR").count(), 3, "{comptime:#?}");
    assert!(!comptime.iter().any(|it| it == "CONST" || it == "STATIC"), "{comptime:#?}");
    // Apart from `static` and its space, the same tree as the plain `const` blocks'.
    let stripped: Vec<_> = comptime
        .iter()
        .enumerate()
        .filter(|(i, it)| {
            *it != "STATIC_KW \"static\""
                && !(*it == "WHITESPACE \" \""
                    && comptime.get(i + 1).is_some_and(|n| n == "STATIC_KW \"static\""))
        })
        .map(|(_, it)| it.clone())
        .collect();
    assert_eq!(stripped, plain);
}

/// `const static` before a closure's `|`, and `const` and `static` items, parse as before.
#[test]
fn const_static_without_a_brace_is_as_before() {
    let tree =
        clean("const X: u8 = 1; static Y: u8 = 2; fn f() { const Z: u8 = 3; let c = const static || 1; }");
    assert!(tree.iter().any(|it| it == "CONST"), "{tree:#?}");
    assert!(tree.iter().any(|it| it == "STATIC"), "{tree:#?}");
    assert!(tree.iter().any(|it| it == "CLOSURE_EXPR"), "{tree:#?}");
    let blocks = tree.iter().filter(|it| *it == "BLOCK_EXPR").count();
    assert_eq!(blocks, 1, "the function's body, no `const static` block: {tree:#?}");
}

#[test]
fn inline_for_is_a_for_expr_with_an_inline_token() {
    let inline = clean("fn f() { inline for x in r { g(x); } inline for (k, v) in &r { h(k, v); } 'a: inline for y in t { g(y); } }");
    assert_eq!(inline.iter().filter(|it| *it == "FOR_EXPR").count(), 3, "{inline:#?}");
    assert_eq!(inline.iter().filter(|it| *it == "INLINE_KW \"inline\"").count(), 3, "{inline:#?}");
    assert!(has_run(&inline, &["INLINE_KW \"inline\"", "WHITESPACE \" \"", "FOR_KW \"for\""]), "{inline:#?}");
}

#[test]
fn inline_identifier_has_zero_conflict_without_for() {
    let tree = clean("#[inline] fn f() { let inline = 1; let y = inline + 2; }");
    assert!(!tree.iter().any(|it| it == "FOR_EXPR"), "{tree:#?}");
    assert!(!tree.iter().any(|it| it == "INLINE_KW \"inline\""), "{tree:#?}");
    assert!(tree.iter().filter(|it| *it == "IDENT \"inline\"").count() >= 3, "{tree:#?}");
}

#[test]
fn for_fields_where_predicate_parses_cleanly() {
    let fn_tree = clean(
        "fn to_json<T>(v: &T, out: &mut Buf) where for<F in fields(T)> F: FieldCodec + Copy {}",
    );
    assert!(
        has_run(
            &fn_tree,
            &[
                "WHERE_PRED",
                "FOR_BINDER",
                "FOR_KW \"for\"",
                "L_ANGLE \"<\"",
                "NAME",
                "IDENT \"F\"",
                "WHITESPACE \" \"",
                "IN_KW \"in\"",
                "WHITESPACE \" \"",
                "IDENT \"fields\"",
                "L_PAREN \"(\"",
                "PATH_TYPE",
            ]
        ),
        "{fn_tree:#?}"
    );
    assert!(has_run(&fn_tree, &["R_PAREN \")\"", "R_ANGLE \">\""]), "{fn_tree:#?}");

    // Works across impl, trait, struct, enum, generic trait args, and compound container types.
    for item in [
        "impl<T> FieldCodec for T where for<F in fields(T)> F: FieldCodec {}",
        "trait Encode<T> where for<F in fields(T)> F: FieldCodec<Buf> + Copy {}",
        "struct Wrap<T> where for<F in fields(T)> F: Copy { inner: T }",
        "enum Choice<T> where for<F in fields(Foo<T>)> F: Copy + Send { A(T) }",
        "fn multi<T, U>() where T: Sized, for<F in fields(T)> F: FieldCodec + Copy, for<'a> U: Fn(&'a str) {}",
    ] {
        let tree = clean(item);
        assert!(tree.iter().any(|it| it == "FOR_BINDER"), "{item}: {tree:#?}");
        assert!(tree.iter().any(|it| it == "IN_KW \"in\""), "{item}: {tree:#?}");
    }

    // Malformed field-quantified binders recover cleanly with parse errors.
    for bad in [
        "fn f<T>() where for<F in fields()> F: Copy {}",
        "fn f<T>() where for<F in > F: Copy {}",
        "fn f<T>() where for<F in fields> F: Copy {}",
    ] {
        let (_, errors) = parse_lines(bad, Edition::CURRENT);
        assert!(!errors.is_empty(), "expected parse error for `{bad}`");
    }
}

#[test]
fn comptime_for_in_impl_blocks_and_interp_idents_are_blaze_edition_gated() {
    let src = r#"
        impl User {
            comptime for f in User::FIELDS {
                pub fn {f.name}(&self) -> &f.ty { &self.[f] }
                pub fn set_{f.name}(&mut self, val: f.ty) { self.[f] = val; }
                pub fn with_{f.name}_opt(mut self, val: Option<f.ty>) -> Self { self }
            }
        }
    "#;

    for blaze_ed in BlazeEdition::ALL {
        let (tree, errors) =
            parse_with_extensions(src, blaze_ed.rust(), blaze_ed.default_extensions());
        assert!(errors.is_empty(), "{blaze_ed:?}: {errors:#?}\n{tree:#?}");
        assert!(
            has_run(&tree, &["FOR_EXPR", "COMPTIME_KW \"comptime\"", "WHITESPACE \" \"", "FOR_KW \"for\""]),
            "{blaze_ed:?}: {tree:#?}"
        );
        assert_eq!(tree.iter().filter(|it| *it == "FN").count(), 3, "{tree:#?}");
        assert_eq!(tree.iter().filter(|it| *it == "ASSOC_ITEM_LIST").count(), 2, "{tree:#?}");
    }

    // Plain Rust editions (`Extensions::NONE`) never accept `comptime for` inside `impl`, while
    // keeping ordinary `fn comptime()` methods 100% unaffected.
    for edition in Edition::iter() {
        let (_, errors) = parse_with_extensions(src, edition, Extensions::NONE);
        assert!(!errors.is_empty(), "plain Rust {edition:?} must reject `comptime for` in impl");

        let plain = "impl User { pub fn comptime(&self) -> u32 { 1 } }";
        let (tree, plain_errors) = parse_with_extensions(plain, edition, Extensions::NONE);
        assert!(plain_errors.is_empty(), "{edition:?}: {plain_errors:#?}");
        assert!(!tree.iter().any(|it| it == "COMPTIME_KW \"comptime\""), "{tree:#?}");
    }
}

#[test]
fn nested_comptime_functions_and_records_obey_the_recursion_limit() {
    // `comptime` remains a path before a record literal.
    for (open, leaf) in [("comptime fn f() { ", ""), ("comptime { value: ", "0")] {
        for depth in [2, 512] {
            let src = format!("fn outer() {{ {}{leaf}{} }}", open.repeat(depth), "}".repeat(depth));
            let (_, errors) = parse_with_extensions(&src, Edition::Edition2024, Extensions::BLAZE_2027);
            if depth == 2 {
                assert!(errors.is_empty(), "{src}: {errors:?}");
            } else {
                assert!(errors.iter().any(|e| e == "recursion limit exceeded"), "{open}");
            }
        }
    }
}

#[test]
fn comptime_structural_type_aliases_and_struct_from_parse_cleanly() {
    let src = r#"
        comptime fn Partial(comptime T: Type) -> Type {
            Type::struct_from(.{ fields: T::FIELDS, repr: StructRepr::Rust })
        }
        type UserPatch = Partial(User);
        impl<T: Reflect> HasPartial for T {
            type Patch = Partial(T);
        }
    "#;
    let ext = BlazeEdition::Blaze2026_11.default_extensions();
    let (tree, errors) = parse_with_extensions(src, Edition::Edition2024, ext);
    assert!(errors.is_empty(), "{errors:#?}\n{tree:#?}");
    assert_eq!(tree.iter().filter(|it| *it == "TYPE_ALIAS").count(), 2, "{tree:#?}");
    assert_eq!(tree.iter().filter(|it| *it == "PARENTHESIZED_ARG_LIST").count(), 2, "{tree:#?}");
}

#[test]
fn comptime_for_item_level_type_lists_and_const_lists_are_blaze_edition_gated() {
    let inline_src = r#"
        comptime for T in [u8, u16, u32, u64] {
            impl Marker for T {}
        }
    "#;
    let const_src = r#"
        comptime for T in PRIM_TYPES {
            impl Marker for T {}
        }
    "#;
    let rich_src = r#"
        #[cfg(test)]
        comptime for T in [(), bool, char, u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize, f32, f64] {
            impl OwnedMarker for T {}
            impl Codec for T {
                fn tag() -> u8 { 0 }
            }
        }
        mod inner {
            comptime for (U, S) in [(u8, i8), (u16, i16)] {
                impl Twin<S> for U {}
            }
            comptime for A in [u8, u16] {
                comptime for B in [i8, i16] {
                    impl Pair<B> for A {}
                }
            }
        }
    "#;

    for blaze_ed in BlazeEdition::ALL {
        let ext = blaze_ed.default_extensions();
        let (inline_tree, inline_errors) = parse_with_extensions(inline_src, blaze_ed.rust(), ext);
        assert!(inline_errors.is_empty(), "{blaze_ed:?}: {inline_errors:#?}\n{inline_tree:#?}");
        assert!(
            has_run(
                &inline_tree,
                &["FOR_EXPR", "COMPTIME_KW \"comptime\"", "WHITESPACE \" \"", "FOR_KW \"for\""]
            ),
            "{blaze_ed:?}: {inline_tree:#?}"
        );
        assert_eq!(inline_tree.iter().filter(|it| *it == "IMPL").count(), 1, "{inline_tree:#?}");
        assert_eq!(
            inline_tree.iter().filter(|it| *it == "ITEM_LIST").count(),
            1,
            "{inline_tree:#?}"
        );

        let (const_tree, const_errors) = parse_with_extensions(const_src, blaze_ed.rust(), ext);
        assert!(const_errors.is_empty(), "{blaze_ed:?}: {const_errors:#?}\n{const_tree:#?}");
        assert!(
            has_run(
                &const_tree,
                &["IN_KW \"in\"", "WHITESPACE \" \"", "PATH_EXPR"]
            ),
            "{blaze_ed:?}: {const_tree:#?}"
        );
        assert_eq!(const_tree.iter().filter(|it| *it == "IMPL").count(), 1, "{const_tree:#?}");

        let (rich_tree, rich_errors) = parse_with_extensions(rich_src, blaze_ed.rust(), ext);
        assert!(rich_errors.is_empty(), "{blaze_ed:?}: {rich_errors:#?}\n{rich_tree:#?}");
        assert_eq!(rich_tree.iter().filter(|it| *it == "FOR_EXPR").count(), 4, "{rich_tree:#?}");
        assert_eq!(rich_tree.iter().filter(|it| *it == "IMPL").count(), 4, "{rich_tree:#?}");
        assert_eq!(rich_tree.iter().filter(|it| *it == "TUPLE_PAT").count(), 1, "{rich_tree:#?}");
    }

    // Plain Rust editions (`Extensions::NONE`) never accept item-level `comptime for`, while
    // keeping ordinary `fn comptime()` and `struct comptime;` 100% unaffected.
    for edition in Edition::iter() {
        let (_, inline_err) = parse_with_extensions(inline_src, edition, Extensions::NONE);
        assert!(
            !inline_err.is_empty(),
            "plain Rust {edition:?} must reject item-level `comptime for`"
        );
        let (_, const_err) = parse_with_extensions(const_src, edition, Extensions::NONE);
        assert!(
            !const_err.is_empty(),
            "plain Rust {edition:?} must reject item-level `comptime for` over PRIM_TYPES"
        );

        let plain = "struct comptime; fn comptime() -> u32 { 1 }";
        let (tree, plain_errors) = parse_with_extensions(plain, edition, Extensions::NONE);
        assert!(plain_errors.is_empty(), "{edition:?}: {plain_errors:#?}");
        assert!(!tree.iter().any(|it| it == "COMPTIME_KW \"comptime\""), "{tree:#?}");
    }
}
