use super::{ITEM_RECOVERY_SET, item_or_macro};
use crate::SyntaxKind::{
    ASSOC_ITEM_LIST, BANG, BY_KW, COLON, COLON2, COMMA, COMPTIME_KW, CONST_KW, DOT, EOF, EQ, EQ2,
    FAT_ARROW, FOR_EXPR, FOR_KW, IDENT, IMPL, IMPL_DELEGATE, IMPL_KW, IN_KW, LIFETIME_IDENT,
    L_ANGLE, L_CURLY, L_PAREN, POUND, PROOF_KW, R_ANGLE, R_CURLY, SEMICOLON, SPEC_CLAUSE, TRAIT,
    TRAIT_KW, UNDERSCORE, UNSAFE_KW,
};
use crate::grammar::{
    Marker, Parser, Sink, attributes, depth_limit_error, error_block, expressions, generic_params,
    name, name_r, params, paths, types,
};

// test trait_item
// trait T { fn new() -> Self; }
pub(super) fn trait_<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    p.bump(TRAIT_KW);
    name_r(p, ITEM_RECOVERY_SET);

    // test trait_item_generic_params
    // trait X<U: Debug + Display> {}
    generic_params::opt_generic_param_list(p);

    if p.eat(EQ) {
        // test trait_alias
        // trait Z<U> = T<U>;
        generic_params::bounds_without_colon(p);

        // test trait_alias_where_clause
        // trait Z<U> = T<U> where U: Copy;
        // trait Z<U> = where Self: T<U>;
        generic_params::opt_where_clause(p);
        p.expect_token(SEMICOLON);
        m.complete(p, TRAIT);
        return;
    }

    if p.at(COLON) {
        // test trait_item_bounds
        // trait T: Hash + Clone {}
        generic_params::bounds(p);
    }

    // test trait_item_where_clause
    // trait T where Self: Copy {}
    generic_params::opt_where_clause(p);

    if p.at(L_CURLY) {
        trait_item_list(p);
    } else {
        p.error("expected `{`");
    }
    m.complete(p, TRAIT);
}

// test impl_item
// impl S {}
pub(super) fn impl_<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    p.bump(IMPL_KW);
    if p.at(L_ANGLE) && not_a_qualified_path(p) {
        generic_params::opt_generic_param_list(p);
    }

    // test impl_item_const
    // impl const Send for S {}
    p.eat(CONST_KW);

    // Only a following trait path makes `!` a polarity marker. Leave `! where`
    // and `unsafe fn()` intact for the type parser.
    let bang = usize::from(p.at(UNSAFE_KW));
    // test impl_item_never_type
    // impl ! {}
    if p.nth_at(bang, BANG) && paths::PATH_FIRST.contains(p.nth(bang + 1)) {
        p.eat(UNSAFE_KW);
        // test impl_item_neg
        // impl !Send for S {}
        p.bump(BANG);
    }
    impl_type(p);
    let is_trait_impl = if p.eat(FOR_KW) {
        impl_type(p);
        true
    } else {
        false
    };
    let mut has_delegate = false;
    if is_trait_impl && p.at_contextual_kw(BY_KW) {
        impl_delegate_clause(p);
        has_delegate = true;
    }
    let can_delegate = is_trait_impl && !has_delegate;
    generic_params::opt_where_clause_with_delegation(p, can_delegate);
    if can_delegate && p.at_contextual_kw(BY_KW) {
        impl_delegate_clause(p);
        has_delegate = true;
    }
    if p.at(L_CURLY) {
        assoc_items_with_mode(p, false, is_trait_impl);
    } else if has_delegate && p.eat(SEMICOLON) {
        // Full trait delegation with zero explicit overrides: `impl Trait for T by self.inner;`
    } else {
        p.error(if has_delegate { "expected `{` or `;`" } else { "expected `{`" });
    }
    m.complete(p, IMPL);
}

/// Parses a contextual trait delegation clause: `by <expr>` on `impl Trait for T by <expr> ...`.
fn impl_delegate_clause<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at_contextual_kw(BY_KW));
    let m = p.start();
    p.bump_remap(BY_KW);
    p.in_full(expressions::expr_no_struct);
    m.complete(p, IMPL_DELEGATE);
}

pub(crate) fn trait_item<S: Sink>(p: &mut Parser<'_, S>, stop_on_r_curly: bool) {
    if p.blaze_comptime_enabled() && at_trait_law_item(p) {
        trait_law_item(p);
    } else {
        item_or_macro(p, stop_on_r_curly, false, true);
    }
}

/// The items of a trait, whose methods may leave parameters unnamed before the 2018 edition.
pub(crate) fn trait_item_list<S: Sink>(p: &mut Parser<'_, S>) {
    assoc_items_with_mode(p, true, false);
}

// test assoc_item_list
// impl F {
//     type A = i32;
//     const B: i32 = 92;
//     fn foo() {}
//     fn bar(&self) {}
// }
fn assoc_items_with_mode<S: Sink>(p: &mut Parser<'_, S>, is_in_trait: bool, is_trait_impl: bool) {
    assert!(p.at(L_CURLY));

    let m = p.start_list(ASSOC_ITEM_LIST);
    p.bump(L_CURLY);
    // test assoc_item_list_inner_attrs
    // impl S { #![attr] }
    attributes::inner_attrs(p);

    while !p.at(EOF) && !p.at(R_CURLY) {
        if p.at(L_CURLY) {
            error_block(p, "expected an item");
            continue;
        }
        if is_in_trait {
            trait_item(p, true);
            continue;
        }
        if is_trait_impl
            && !p.in_comptime_for()
            && p.blaze_comptime_enabled()
            && at_impl_proof_item(p)
        {
            impl_proof_item(p);
            continue;
        }
        impl_item(p, true);
    }
    p.expect_token(R_CURLY);
    m.complete(p, ASSOC_ITEM_LIST);
}

pub(crate) fn impl_item<S: Sink>(p: &mut Parser<'_, S>, stop_on_r_curly: bool) {
    if p.blaze_comptime_enabled() && p.at_contextual_kw(COMPTIME_KW) && p.nth_at(1, FOR_KW) {
        comptime_for_assoc_item(p);
    } else {
        item_or_macro(p, stop_on_r_curly, false, false);
    }
}

/// Whether the parser is positioned at a Blaze-edition trait law item:
/// `law <ident>([<params>]): <expr>;` or `law <ident><generics>([<params>]): <expr>;`.
///
/// Strictly bounded lookahead (`n <= 2`) and strictly gated on `p.blaze_comptime_enabled()`, so
/// plain Rust editions (`2015`..`2024`, `Extensions::NONE`) never enter this branch. No valid Rust
/// trait item starts with two consecutive `IDENT` tokens followed by `(` or `<` (`default`/`pure`/
/// `comptime` modifiers are followed by `fn`/`type`/`const`, and macro calls by `!` or `::`).
fn at_trait_law_item<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.at(IDENT) && p.nth_at(1, IDENT) && matches!(p.nth(2), L_PAREN | L_ANGLE)
}

/// Whether the parser is positioned at a Blaze-edition erased impl proof item:
/// `proof <ident> = <expr_or_lean_ref>;`.
///
/// Strictly bounded lookahead (`n <= 2`) and strictly gated on `p.blaze_comptime_enabled()`. No
/// valid Rust impl item starts with `IDENT IDENT =` (not `==` or `=>`).
fn at_impl_proof_item<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.at_contextual_kw(PROOF_KW)
        && p.nth_at(1, IDENT)
        && p.nth_at(2, EQ)
        && !p.nth_at(2, EQ2)
        && !p.nth_at(2, FAT_ARROW)
}

/// Parses an erased `law <ident>([<params>]): <expr>;` specification inside a `trait` block
/// (Blaze edition / extensions gated, bounded by parser recursion depth, erased before runtime
/// codegen).
fn trait_law_item<S: Sink>(p: &mut Parser<'_, S>) {
    if p.with_depth(trait_law_item_here).is_none() {
        depth_limit_error(p);
    }
}

fn trait_law_item_here<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(at_trait_law_item(p));
    let m = p.start();
    // Contextual `law` lead identifier (verified as exact `"law"` during ZIR extraction).
    p.bump(IDENT);
    name(p);
    generic_params::opt_generic_param_list(p);
    if p.at(L_PAREN) {
        params::param_list_fn_def(p, false);
    } else {
        p.error("expected `(` for trait law parameter list");
    }
    p.expect_token(COLON);
    // Laws are part of the trait's verified specification: parse in full even in outline mode.
    p.in_full(|p| {
        expressions::expr(p);
    });
    p.expect_token(SEMICOLON);
    m.complete(p, SPEC_CLAUSE);
}

/// Parses an erased `proof <ident> = <expr_or_lean_ref>;` item inside an `impl` block
/// (Blaze edition / extensions gated, bounded by parser recursion depth, erased before runtime
/// codegen).
///
/// Accepts either an external theorem reference (`lean:BlazeLir.LawfulTraits.nat_ord_refl`) or a
/// proof expression (`auto`, algebraic witness, etc.).
fn impl_proof_item<S: Sink>(p: &mut Parser<'_, S>) {
    if p.with_depth(impl_proof_item_here).is_none() {
        depth_limit_error(p);
    }
}

fn impl_proof_item_here<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(at_impl_proof_item(p));
    let m = p.start();
    // Contextual `proof` lead identifier (verified as exact `"proof"` during ZIR extraction).
    p.bump(IDENT);
    name(p);
    p.expect_token(EQ);
    if p.at(IDENT) && p.nth_at(1, COLON) && !p.nth_at(1, COLON2) {
        // External proof reference, e.g. `lean:BlazeLir.LawfulTraits.nat_ord_refl`.
        p.bump(IDENT);
        p.bump(COLON);
        if p.at(IDENT) {
            p.bump(IDENT);
            while p.eat(DOT) {
                if !p.eat(IDENT) {
                    p.error("expected identifier segment in proof reference");
                    break;
                }
            }
        } else {
            p.error("expected theorem path after proof scheme `:`");
        }
    } else {
        p.in_full(|p| {
            expressions::expr(p);
        });
    }
    p.expect_token(SEMICOLON);
    m.complete(p, SPEC_CLAUSE);
}

/// Parses `comptime for <ident> in <expr> { <assoc-items>* }` inside an `impl` block
/// (Blaze edition / extensions gated, bounded by parser recursion depth).
fn comptime_for_assoc_item<S: Sink>(p: &mut Parser<'_, S>) {
    if p.with_depth(comptime_for_assoc_item_here).is_none() {
        depth_limit_error(p);
    }
}

fn comptime_for_assoc_item_here<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at_contextual_kw(COMPTIME_KW) && p.nth_at(1, FOR_KW));
    let m = p.start();
    p.bump_remap(COMPTIME_KW);
    p.bump(FOR_KW);
    if p.at(IDENT) {
        name(p);
    } else if p.at(UNDERSCORE) {
        p.bump(UNDERSCORE);
    } else {
        p.error("expected loop binding identifier after `comptime for`");
    }
    p.expect_token(IN_KW);
    p.in_full(expressions::expr_no_struct);
    if p.at(L_CURLY) {
        p.with_comptime_for(|p| assoc_items_with_mode(p, false, false));
    } else {
        p.error("expected `{`");
    }
    m.complete(p, FOR_EXPR);
}

// test impl_type_params
// impl<const N: u32> Bar<N> {}
fn not_a_qualified_path<S: Sink>(p: &Parser<'_, S>) -> bool {
    // There's an ambiguity between generic parameters and qualified paths in impls.
    // If we see `<` it may start both, so we have to inspect some following tokens.
    // The following combinations can only start generics,
    // but not qualified paths (with one exception):
    //     `<` `>` - empty generic parameters
    //     `<` `#` - generic parameters with attributes
    //     `<` `const` - const generic parameters
    //     `<` (LIFETIME_IDENT|IDENT) `>` - single generic parameter
    //     `<` (LIFETIME_IDENT|IDENT) `,` - first generic parameter in a list
    //     `<` (LIFETIME_IDENT|IDENT) `:` - generic parameter with bounds
    //     `<` (LIFETIME_IDENT|IDENT) `=` - generic parameter with a default
    // The only truly ambiguous case is
    //     `<` IDENT `>` `::` IDENT ...
    // we disambiguate it in favor of generics (`impl<T> ::absolute::Path<T> { ... }`)
    // because this is what almost always expected in practice, qualified paths in impls
    // (`impl <Type>::AssocTy { ... }`) aren't even allowed by type checker at the moment.
    // Both `<out T>` and `<u8 is 1 as Tr>` start with two identifiers.
    let after_name = |n| {
        matches!(p.nth(n), R_ANGLE | COMMA | EQ) || (p.nth(n) == COLON && !p.nth_at(n, COLON2))
    };
    [POUND, R_ANGLE, CONST_KW].contains(&p.nth(1))
        || (generic_params::variance(p, 1) && after_name(3))
        || ([LIFETIME_IDENT, IDENT].contains(&p.nth(1)) && after_name(2))
}

// test_err impl_type
// impl Type {}
// impl Trait1 for T {}
// impl impl NotType {}
// impl Trait2 for impl NotType {}
pub(crate) fn impl_type<S: Sink>(p: &mut Parser<'_, S>) {
    if p.at(IMPL_KW) {
        p.error("expected trait or type");
        return;
    }
    types::type_(p);
}

#[cfg(test)]
mod tests {
    use crate::{BlazeEdition, Edition, Extensions, LexedStr, StrStep, Tokens, TopEntryPoint};

    fn parse_with_extensions(
        text: &str,
        edition: Edition,
        extensions: Extensions,
    ) -> (Vec<String>, Vec<String>) {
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

    #[test]
    fn modified_generic_parameters_keep_their_names_and_node_kinds() {
        for (src, types, constants) in [
            ("struct Map<out K: Eq, in I, inv V = ()>;", 3, 0),
            ("struct Buf<#[a] comptime A: Align, comptime N: usize = 4>;", 0, 2),
            ("fn f<comptime, out, inv>() {}", 3, 0),
            ("fn f<comptime: T, out: T, inv: T>() {}", 3, 0),
            ("impl<comptime N: Align> Buf<N> {}", 0, 1),
            ("impl<out T> Box<T> {}", 1, 0),
            ("impl<in T> Sink<T> {}", 1, 0),
            ("impl<inv T> Cell<T> {}", 1, 0),
        ] {
            let (tree, errors) = parse_with_extensions(src, Edition::Edition2024, Extensions::ALL_BLAZE);
            assert!(errors.is_empty(), "{src}: {errors:?}");
            assert_eq!(tree.iter().filter(|s| s.as_str() == "TYPE_PARAM").count(), types, "{src}");
            assert_eq!(tree.iter().filter(|s| s.as_str() == "CONST_PARAM").count(), constants, "{src}");
        }
        // Source-aware lowering validates the spelling of a modifier.
        for src in ["struct S<inv T>;", "struct S<out T>;", "struct S<in T>;", "struct S<comptime N: T>;"] {
            let (_, errors) = parse_with_extensions(src, Edition::Edition2024, Extensions::NONE);
            assert!(!errors.is_empty(), "{src}");
        }
    }

    #[test]
    fn impl_bang_is_a_type_unless_it_introduces_a_trait_path() {
        for (src, ty) in [
            ("impl ! {}", "NEVER_TYPE"),
            ("impl ! where Self: Sized {}", "NEVER_TYPE"),
            ("impl<T> ! where T: Copy {}", "NEVER_TYPE"),
            ("impl !Trait for Foo {}", "PATH_TYPE"),
            ("impl unsafe !Trait for Foo {}", "PATH_TYPE"),
            ("impl !Foo::Bar for Baz {}", "PATH_TYPE"),
            ("impl unsafe fn() {}", "FN_PTR_TYPE"),
        ] {
            let (tree, errors) = parse_with_extensions(src, Edition::Edition2024, Extensions::NONE);
            assert!(errors.is_empty(), "{src}: {errors:?}");
            let first_type = tree.iter().find(|node| node.ends_with("_TYPE"));
            assert_eq!(first_type.map(String::as_str), Some(ty), "{src}");
        }
    }

    #[test]
    fn reparse_laws_in_traits_and_proofs_with_the_impl_header() {
        use crate::{
            Reparser, Step,
            SyntaxKind::{ASSOC_ITEM_LIST, IMPL, L_CURLY, SPEC_CLAUSE, TRAIT},
        };

        let Some(list) = Reparser::for_node(ASSOC_ITEM_LIST, Some(L_CURLY), Some(TRAIT)) else {
            panic!("missing trait item list reparser");
        };
        assert!(Reparser::for_node(ASSOC_ITEM_LIST, Some(L_CURLY), Some(IMPL)).is_none());
        let ext = BlazeEdition::Blaze2026_11.default_extensions();
        for (entry, src) in [
            (Reparser::trait_item(), "law ok(): true;"),
            (list, "{ law ok(): true; }"),
            (Reparser::top_level_item(), "impl T for S { proof ok = auto; }"),
        ] {
            let lexed = LexedStr::new(Edition::Edition2024, src);
            let input = lexed.to_input(Edition::Edition2024);
            let output = entry.parse(input.tokens().with_extensions(ext));
            assert!(!output.iter().any(|s| matches!(s, Step::Error { .. })), "{src}");
            assert_eq!(
                output.iter().filter(|s| matches!(s, Step::Enter { kind: SPEC_CLAUSE })).count(),
                1,
                "{src}"
            );
        }
    }

    #[test]
    fn misspelled_proof_is_not_a_spec_clause() {
        let (tree, errors) = parse_with_extensions(
            "impl T for S { prooff ok = auto; }",
            Edition::CURRENT,
            Extensions::ALL_BLAZE,
        );
        assert!(!errors.is_empty(), "{tree:?}");
        assert!(!tree.iter().any(|node| node == "SPEC_CLAUSE"), "{tree:?}");
    }

    #[test]
    fn trait_laws_and_impl_proofs_parse_in_blaze_editions_only() {
        let src = r#"
            trait LawfulOrd<T> {
                fn cmp(&self, a: &T, b: &T) -> Ordering;
                law reflexive(&self, a: &T): self.cmp(a, a) == Ordering::Equal;
                law antisymmetric(&self, a: &T, b: &T): self.cmp(a, b) == self.cmp(b, a).reverse();
                law transitive(&self, a: &T, b: &T, c: &T): !(self.cmp(a, b) != Ordering::Greater && self.cmp(b, c) != Ordering::Greater) || self.cmp(a, c) != Ordering::Greater;
            }

            impl LawfulOrd<i64> for NaturalOrd {
                fn cmp(&self, a: &i64, b: &i64) -> Ordering { a.cmp(b) }
                proof reflexive = lean:BlazeLir.LawfulTraits.nat_ord_refl;
                proof antisymmetric = lean:BlazeLir.LawfulTraits.nat_ord_antisymm;
                proof transitive = auto;
            }
        "#;

        for blaze_ed in BlazeEdition::ALL {
            let (tree, errors) =
                parse_with_extensions(src, blaze_ed.rust(), blaze_ed.default_extensions());
            assert!(errors.is_empty(), "{blaze_ed:?}: {errors:#?}\n{tree:#?}");
            assert_eq!(
                tree.iter().filter(|it| *it == "SPEC_CLAUSE").count(),
                6,
                "{blaze_ed:?}: expected 3 trait laws + 3 impl proofs in {tree:#?}"
            );
            assert_eq!(
                tree.iter().filter(|it| *it == "FN").count(),
                2,
                "{blaze_ed:?}: laws/proofs must not become FN items: {tree:#?}"
            );
        }

        // Plain Rust editions (`2015`..`2024`, `Extensions::NONE`) must reject `law`/`proof`
        // items while leaving ordinary `fn law` / `fn proof` methods 100% untouched.
        for edition in Edition::iter() {
            let (_, errors) = parse_with_extensions(src, edition, Extensions::NONE);
            assert!(
                !errors.is_empty(),
                "plain Rust {edition:?} must reject `law`/`proof` syntax"
            );

            let plain = r#"
                trait Plain {
                    fn law(&self) -> bool;
                    fn proof(&self) -> u32;
                }
                impl Plain for () {
                    fn law(&self) -> bool { true }
                    fn proof(&self) -> u32 { 42 }
                }
            "#;
            let (tree, plain_errors) = parse_with_extensions(plain, edition, Extensions::NONE);
            assert!(plain_errors.is_empty(), "{edition:?}: {plain_errors:#?}");
            assert!(!tree.iter().any(|it| it == "SPEC_CLAUSE"), "{tree:#?}");
        }
    }

    #[test]
    fn pattern_domain_trait_laws_and_expr_proofs_parse_cleanly() {
        let src = r#"
            trait PatternDomain<T> {
                type Pat;
                fn matches(pat: &Self::Pat, val: &T) -> bool;
                fn is_subset(a: &Self::Pat, b: &Self::Pat) -> bool;
                fn missing_witness(universe: &Self::Pat, covered: &[Self::Pat]) -> Option<T>;
                law subset_sound(a: &Self::Pat, b: &Self::Pat, x: &T): !Self::is_subset(a, b) || !Self::matches(a, x) || Self::matches(b, x);
                law exhaustive_sound(u: &Self::Pat, covered: &[Self::Pat], x: &T): Self::missing_witness(u, covered).is_some() || !Self::matches(u, x) || covered.iter().any(|arm| Self::matches(arm, x));
            }

            impl PatternDomain<i64> for IntIntervalDomain {
                type Pat = IntIntervalPat;
                fn matches(pat: &Self::Pat, val: &i64) -> bool { false }
                fn is_subset(a: &Self::Pat, b: &Self::Pat) -> bool { false }
                fn missing_witness(universe: &Self::Pat, covered: &[Self::Pat]) -> Option<i64> { None }
                proof subset_sound = lean:BlazeLir.LawfulTraits.int_interval_subset_sound;
                proof exhaustive_sound = lean:BlazeLir.LawfulTraits.int_interval_exhaustive_sound;
            }
        "#;

        let ext = BlazeEdition::Blaze2026_11.default_extensions();
        let (tree, errors) = parse_with_extensions(src, Edition::Edition2024, ext);
        assert!(errors.is_empty(), "{errors:#?}\n{tree:#?}");
        assert_eq!(tree.iter().filter(|it| *it == "SPEC_CLAUSE").count(), 4, "{tree:#?}");
    }
}
