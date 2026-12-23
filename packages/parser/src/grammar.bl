//! This is the actual "grammar" of the Rust language.
//!
//! Each function in this module and its children corresponds
//! to a production of the formal grammar. Submodules roughly
//! correspond to different *areas* of the grammar. By convention,
//! each submodule imports the productions it needs by name and
//! exposes shared productions via `pub(super)`.
//!
//! See docs for [`Parser`] to learn about API,
//! available to the grammar, and see docs for [`Event`](super::event::Event)
//! to learn how this actually manages to produce parse trees.
//!
//! Code in this module also contains inline tests, which start with
//! `// test name-of-the-test` comment and look like this:
//!
//! ```text
//! // test function_with_zero_parameters
//! // fn foo() {}
//! ```
//!
//! After adding a new inline-test, run `cargo test -p xtask` to
//! extract it as a standalone text-fixture into
//! `packages/syntax/test_data/parser/`, and run `cargo test` once to
//! create the "gold" value.
//!
//! Coding convention: rules like `where_clause` always produce either a
//! node or an error, rules like `opt_where_clause` may produce nothing.
//! Non-opt rules typically start with `assert!(p.at(FIRST_TOKEN))`, the
//! caller is responsible for branching on the first token.

mod attributes;
mod expressions;
mod generic_args;
mod generic_params;
mod items;
mod params;
mod paths;
mod patterns;
mod types;
mod uniq;
mod verify;

use crate::{
    SyntaxKind::{
        self, ABI, ASSOC_ITEM_LIST, AS_KW, BLOCK_EXPR, COLON, COMMA, CRATE_KW, DEFER_EXPR, EOF,
        ERRDEFER_EXPR, ERROR, EXTERN_ITEM_LIST, EXTERN_KW, FOR_EXPR, IDENT, IF_EXPR, INT_NUMBER,
        IN_KW, ITEM_LIST, LAZY_BODY, LET_KW, LIFETIME, LIFETIME_IDENT, LOOP_EXPR, L_BRACK, L_CURLY,
        L_PAREN, MATCH_ARM_LIST, MATCH_EXPR, NAME, NAME_REF, PUB_KW, RECORD_EXPR_FIELD_LIST,
        RECORD_FIELD_LIST, RECORD_TYPE, RENAME, RET_TYPE, R_CURLY, R_PAREN, SELF_KW, SELF_TYPE_KW,
        STRING, SUPER_KW, THIN_ARROW, TOKEN_TREE, TRAIT, UNDERSCORE, USE_TREE_LIST, VARIANT_LIST,
        VISIBILITY, VISIBILITY_INNER, WHILE_EXPR, WITH_EXPR,
    },
    TokenSet,
    parser::{CompletedMarker, Marker, Parser},
    sink::Sink,
};

pub(crate) mod entry {
    pub(crate) mod prefix {
        use crate::grammar::{
            Parser, Sink, attributes, expressions, items, opt_visibility, paths, patterns, types,
        };

        pub(crate) fn vis<S: Sink>(p: &mut Parser<'_, S>) {
            opt_visibility(p, false);
        }

        pub(crate) fn block<S: Sink>(p: &mut Parser<'_, S>) {
            expressions::block_expr(p);
        }

        pub(crate) fn stmt<S: Sink>(p: &mut Parser<'_, S>) {
            expressions::stmt(p, expressions::Semicolon::Forbidden);
        }

        pub(crate) fn pat<S: Sink>(p: &mut Parser<'_, S>) {
            patterns::pattern_single(p);
        }

        pub(crate) fn pat_top<S: Sink>(p: &mut Parser<'_, S>) {
            patterns::pattern(p);
        }

        pub(crate) fn ty<S: Sink>(p: &mut Parser<'_, S>) {
            types::type_(p);
        }
        pub(crate) fn expr<S: Sink>(p: &mut Parser<'_, S>) {
            expressions::expr(p);
        }
        pub(crate) fn path<S: Sink>(p: &mut Parser<'_, S>) {
            paths::type_path(p);
        }
        pub(crate) fn item<S: Sink>(p: &mut Parser<'_, S>) {
            // `is_in_extern` is set: it only allows `safe fn`, and there is no ambiguity here.
            items::item_fragment(p);
        }
        // Parse a meta item , which excluded [], e.g : #[ MetaItem ]
        pub(crate) fn meta_item<S: Sink>(p: &mut Parser<'_, S>) {
            attributes::meta(p);
        }
    }

    pub(crate) mod top {
        use crate::{
            SyntaxKind::{
                EOF, ERROR, FRONTMATTER, MACRO_ITEMS, MACRO_STMTS, R_CURLY, SHEBANG, SOURCE_FILE,
            },
            grammar::{Parser, Sink, attributes, expressions, items, patterns, top_level_item, types},
        };

        pub(crate) fn source_file<S: Sink>(p: &mut Parser<'_, S>) {
            let m = p.start_list(SOURCE_FILE);
            source_header(p);
            source_items(p, usize::MAX);
            m.complete(p, SOURCE_FILE);
        }

        /// Only this loop sees the goal. A trailing semicolon, a type following
        /// a macro or recovery can take the cursor past it.
        pub(crate) fn source_items<S: Sink>(p: &mut Parser<'_, S>, goal: usize) {
            while p.token_index() < goal && !p.at(EOF) {
                top_level_item(p);
            }
        }

        pub(crate) fn source_header<S: Sink>(p: &mut Parser<'_, S>) {
            // test frontmatter
            // #!/usr/bin/env cargo
            //
            // ---
            // [dependencies]
            // clap = { version = "4.2", features = ["derive"] }
            // ---
            //
            // fn main() {}
            p.eat(SHEBANG);
            p.eat(FRONTMATTER);
            attributes::inner_attrs(p);
        }

        pub(crate) fn macro_stmts<S: Sink>(p: &mut Parser<'_, S>) {
            let m = p.start();

            while !p.at(EOF) {
                if p.at(R_CURLY) {
                    p.err_and_bump("expected expression, item or let statement");
                    continue;
                }
                expressions::stmt(p, expressions::Semicolon::Optional);
            }

            m.complete(p, MACRO_STMTS);
        }

        pub(crate) fn macro_items<S: Sink>(p: &mut Parser<'_, S>) {
            let m = p.start_list(MACRO_ITEMS);
            items::mod_contents(p, false);
            m.complete(p, MACRO_ITEMS);
        }

        pub(crate) fn pattern<S: Sink>(p: &mut Parser<'_, S>) {
            let m = p.start();
            patterns::pattern(p);
            if p.at(EOF) {
                m.abandon(p);
                return;
            }
            while !p.at(EOF) {
                p.bump_any();
            }
            m.complete(p, ERROR);
        }

        pub(crate) fn type_<S: Sink>(p: &mut Parser<'_, S>) {
            let m = p.start();
            let parsed = types::type_checked(p);
            if parsed && p.at(EOF) {
                m.abandon(p);
                return;
            }
            while !p.at(EOF) {
                p.bump_any();
            }
            m.complete(p, ERROR);
        }

        pub(crate) fn expr<S: Sink>(p: &mut Parser<'_, S>) {
            let m = p.start();
            // With no expression, what was read (attributes of none, `/// x` alone) and its
            // error are no one tree, so the `ERROR` node holds them. Empty input reads nothing
            // and leaves the one `ERROR` node of its error.
            let empty = p.at(EOF);
            let parsed = expressions::expr(p).is_some();
            if (parsed || empty) && p.at(EOF) {
                m.abandon(p);
                return;
            }
            while !p.at(EOF) {
                p.bump_any();
            }
            m.complete(p, ERROR);
        }

        pub(crate) fn meta_item<S: Sink>(p: &mut Parser<'_, S>) {
            let m = p.start();
            attributes::meta(p);
            if p.at(EOF) {
                m.abandon(p);
                return;
            }
            while !p.at(EOF) {
                p.bump_any();
            }
            m.complete(p, ERROR);
        }
    }
}

/// One item of a source file, as its top level parses one (`items::mod_contents`).
pub(crate) fn top_level_item<S: Sink>(p: &mut Parser<'_, S>) {
    items::item_or_macro(p, false, true, false);
}

/// One isolated associated item with the name interpolation of a `comptime for` block.
pub(crate) fn comptime_for_item<S: Sink>(p: &mut Parser<'_, S>) {
    p.with_comptime_for(|p| items::impl_item(p, false));
}

/// One trait item in isolation, with no enclosing brace to preserve during recovery.
pub(crate) fn trait_item<S: Sink>(p: &mut Parser<'_, S>) {
    items::trait_item(p, false);
}

/// A `{ .. }` block alone, every body in it parsed: what [`reparser`] gives for a
/// `BLOCK_EXPR`, for any sink.
pub(crate) fn block<S: Sink>(p: &mut Parser<'_, S>) {
    expressions::block_expr(p);
}

pub(crate) fn reparser<S: Sink>(
    node: SyntaxKind,
    first_child: Option<SyntaxKind>,
    parent: Option<SyntaxKind>,
) -> Option<fn(&mut Parser<'_, S>)> {
    let res: fn(&mut Parser<'_, S>) = if node == BLOCK_EXPR {
        // An edit can turn a cleanup block into a constructor of the same name.
        if matches!(parent, Some(DEFER_EXPR | ERRDEFER_EXPR)) {
            return None;
        }
        expressions::block_expr
    } else if node == RECORD_FIELD_LIST && parent? != RECORD_TYPE {
        // A record type's list is read from outside it when it is a generic argument.
        items::record_field_list
    } else if node == RECORD_EXPR_FIELD_LIST {
        items::record_expr_field_list
    } else if node == VARIANT_LIST {
        items::variant_list
    } else if node == MATCH_ARM_LIST {
        items::match_arm_list
    } else if node == USE_TREE_LIST {
        items::use_tree_list
    } else if node == EXTERN_ITEM_LIST {
        items::extern_item_list
    } else if node == TOKEN_TREE && first_child? == L_CURLY {
        items::token_tree
    } else if node == ASSOC_ITEM_LIST && parent == Some(TRAIT) {
        // Only the impl header tells us if proof items are legal.
        items::trait_item_list
    } else if node == ITEM_LIST {
        items::item_list
    } else {
        return None;
    };
    Some(res)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BlockLike {
    Block,
    NotBlock,
}

impl BlockLike {
    fn is_block(self) -> bool {
        self == BlockLike::Block
    }

    fn is_blocklike(kind: SyntaxKind) -> bool {
        matches!(
            kind,
            BLOCK_EXPR | IF_EXPR | WHILE_EXPR | FOR_EXPR | LOOP_EXPR | MATCH_EXPR | DEFER_EXPR | WITH_EXPR
        )
    }
}

const VISIBILITY_FIRST: TokenSet = TokenSet::new(&[PUB_KW]);

/// Check that a skipped function header node covers exactly one decoration.
/// Attribute contents are opaque, but their delimiters must balance.
pub fn valid_fn_decoration(kind: SyntaxKind, edition: crate::Edition, text: &str) -> bool {
    use crate::SyntaxKind::{
        ATTR, DOC_COMMENT, IMPL_RESTRICTION, INNER_DOC_COMMENT, OUTER_DOC_COMMENT, POUND, R_BRACK,
    };

    if kind == DOC_COMMENT {
        return matches!(
            crate::LexedStr::single_token(edition, text),
            Some((OUTER_DOC_COMMENT | INNER_DOC_COMMENT, None))
        );
    }
    let lexed = crate::LexedStr::new(edition, text);
    if lexed.errors().next().is_some() {
        return false;
    }
    let input = lexed.to_input(edition);
    let mut p = Parser::new_fragment(input.tokens());
    let parsed = if kind == ATTR {
        if !p.eat(POUND) || !p.at(L_BRACK) || matches!(p.nth(1), R_BRACK | EOF) {
            return false;
        }
        items::token_tree(&mut p);
        true
    } else if kind == VISIBILITY {
        opt_visibility(&mut p, false)
    } else if kind == IMPL_RESTRICTION {
        items::opt_impl_restriction(&mut p)
    } else {
        false
    };
    parsed && p.at(EOF) && p.finish().1.is_empty()
}

fn opt_visibility<S: Sink>(p: &mut Parser<'_, S>, in_tuple_field: bool) -> bool {
    if !p.at(PUB_KW) {
        return false;
    }

    let m = p.start();
    p.bump(PUB_KW);
    opt_visibility_inner(p, in_tuple_field);
    m.complete(p, VISIBILITY);
    true
}

fn opt_visibility_inner<S: Sink>(p: &mut Parser<'_, S>, in_tuple_field: bool) -> bool {
    if !p.at(L_PAREN) {
        return false;
    }

    // test crate_visibility
    // pub(crate) struct S;
    // pub(self) struct S;
    // pub(super) struct S;

    // test_err crate_visibility_empty_recover
    // pub() struct S;

    // test pub_parens_typepath
    // struct B(pub (super::A));
    // struct B(pub (crate::A,));

    // test pub_tuple_field
    // struct MyStruct(pub (u32, u32));
    // struct MyStruct(pub (u32));
    // struct MyStruct(pub ());

    // test crate_visibility_in
    // pub(in super::A) struct S;
    // pub(in crate) struct S;
    let next = p.nth(1);
    // In a tuple field, (T) can itself be the type, including before a
    // union bar or refinement. Only consume a restriction before a new type.
    let package = in_tuple_field && next == IDENT && p.blaze_enabled_at(1)
        && p.nth(2) == R_PAREN && p.test_at(3, |p| {
            if p.at_contextual_kw(SyntaxKind::IS_KW) {
                return matches!(p.nth(1), COMMA | R_PAREN | EOF)
                    || p.nth_at(1, SyntaxKind::COLON2)
                    || (p.nth(1) == SyntaxKind::L_ANGLE && !verify::at_qualified_path(p, 1))
                    || (p.nth(1) == SyntaxKind::BANG && matches!(p.nth(2), L_PAREN | L_BRACK | L_CURLY));
            }
            p.at_ts(types::TYPE_FIRST) || types::at_record_type(p)
                || types::at_literal_union_member(p)
                || (p.at(SyntaxKind::MUT_KW) && p.nth(1) == L_PAREN)
        });
    let plain = matches!(next, CRATE_KW | SELF_KW | SUPER_KW | IDENT | R_PAREN)
        && p.nth(2) != COLON
        && !(in_tuple_field && matches!(next, IDENT | R_PAREN) && !package);
    if !plain && next != IN_KW {
        return false;
    }
    let m = p.start();
    p.bump(L_PAREN);
    p.eat(IN_KW);
    paths::vis_path(p);
    p.expect_token(R_PAREN);
    m.complete(p, VISIBILITY_INNER);
    true
}

#[cfg(test)]
pub(crate) const TUPLE_FIELD_IS_CASES: &[(&str, &[SyntaxKind])] = {
    use SyntaxKind::{MACRO_TYPE, PAREN_TYPE, PATH_TYPE, PATTERN_TYPE};
    &[
        ("struct S(pub(pkg) is);", &[VISIBILITY_INNER, PATH_TYPE]),
        ("struct S(pub(pkg) is<T>);", &[VISIBILITY_INNER, PATH_TYPE, PATH_TYPE]),
        ("struct S(pub(pkg) is::Inner);", &[VISIBILITY_INNER, PATH_TYPE]),
        ("struct S(pub(pkg) is!());", &[VISIBILITY_INNER, MACRO_TYPE]),
        ("struct S(pub (T) is 1..=5);", &[PATTERN_TYPE, PAREN_TYPE, PATH_TYPE]),
        ("struct S(pub (T) is !null);", &[PATTERN_TYPE, PAREN_TYPE, PATH_TYPE]),
        (
            "struct S(pub (T) is <U as Tr>::LIMIT);",
            &[PATTERN_TYPE, PAREN_TYPE, PATH_TYPE, PATH_TYPE, PATH_TYPE],
        ),
    ]
};

#[test]
fn package_visibility_does_not_take_parenthesized_field_types() {
    use SyntaxKind::{MACRO_TYPE, PAREN_TYPE, PATH_TYPE, PATTERN_TYPE};
    use crate::{Edition, LexedStr, OutlineStep, Step, TopEntryPoint};

    let text = "pub(pkg) fn f() {} pub(in pkg) struct S { pub(pkg) a: u32 }
        struct T(pub(pkg) u32, pub(crate) (u8,), pub (X), pub (pkg), pub (pkg::X),
            pub(pkg) mut(super) i32);
        struct A(pub (T) | U);
        struct B(pub (T) where self > 0);
        struct C(pub (T));
        struct D(pub(pkg) u32);
        struct E(pub (T) is 1..=5);";
    let parse = |text: &str, outline: bool| {
        let lexed = if outline {
            LexedStr::new_outline(Edition::CURRENT, text)
        } else {
            LexedStr::new(Edition::CURRENT, text)
        };
        let input = lexed.to_input(Edition::CURRENT);
        let tokens = input.tokens().with_extensions(crate::Extensions::ALL_BLAZE);
        let output = if outline {
            TopEntryPoint::SourceFile.parse_outline(tokens)
        } else {
            TopEntryPoint::SourceFile.parse(tokens)
        };
        let mut nodes = Vec::new();
        for step in output.steps() {
            match step {
                OutlineStep::Step(Step::Enter { kind }) => {
                    if matches!(kind, VISIBILITY_INNER | PATTERN_TYPE | PAREN_TYPE | PATH_TYPE | MACRO_TYPE) {
                        nodes.push(kind);
                    }
                }
                OutlineStep::Step(Step::Error { msg }) => panic!("{text}: {msg}"),
                OutlineStep::Step(Step::Token { .. } | Step::FloatSplit { .. } | Step::Exit)
                | OutlineStep::Lazy { .. } => {}
            }
        }
        nodes
    };
    for outline in [false, true] {
        let nodes = parse(text, outline);
        assert_eq!(nodes.iter().filter(|&&kind| kind == VISIBILITY_INNER).count(), 8);
        for &(source, expected) in TUPLE_FIELD_IS_CASES {
            assert_eq!(parse(source, outline), expected, "{source} outline={outline}");
        }
    }
}

fn opt_rename<S: Sink>(p: &mut Parser<'_, S>) {
    if p.at(AS_KW) {
        let m = p.start();
        p.bump(AS_KW);
        if !p.eat(UNDERSCORE) {
            name(p);
        }
        m.complete(p, RENAME);
    }
}

fn abi<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(EXTERN_KW));
    let abi = p.start();
    p.bump(EXTERN_KW);
    p.eat(STRING);
    abi.complete(p, ABI);
}

fn opt_ret_type<S: Sink>(p: &mut Parser<'_, S>) -> bool {
    if p.at(THIN_ARROW) {
        let m = p.start();
        p.bump(THIN_ARROW);
        p.with_ret_type(types::type_no_bounds);
        m.complete(p, RET_TYPE);
        true
    } else {
        false
    }
}

fn opt_no_arrow_ret_type<S: Sink>(p: &mut Parser<'_, S>) -> bool {
    if p.at_ts(PATH_NAME_REF_KINDS) {
        let m = p.start();
        p.error("missing thin-arrow `->`");
        types::type_no_bounds(p);
        m.complete(p, RET_TYPE);
        true
    } else {
        false
    }
}

fn name_r<S: Sink>(p: &mut Parser<'_, S>, recovery: TokenSet) {
    if p.at(IDENT) {
        let m = p.start();
        p.bump(IDENT);
        m.complete(p, NAME);
    } else {
        p.err_recover("expected a name", recovery);
    }
}

/// Parses an item name in associated-item position (`fn`, `const`, `type`), allowing checked
/// identifier interpolation (`{f.name}`, `set_{f.name}`, `with_{f.name}_opt`) strictly inside
/// `comptime for` blocks where a valid Rust item name is never followed directly by `{`.
fn assoc_name_r<S: Sink>(p: &mut Parser<'_, S>, recovery: TokenSet) {
    if p.in_comptime_for() && (p.at(L_CURLY) || (p.at(IDENT) && p.nth_at(1, L_CURLY))) {
        interp_name(p);
    } else {
        name_r(p, recovery);
    }
}

fn assoc_name<S: Sink>(p: &mut Parser<'_, S>) {
    assoc_name_r(p, TokenSet::EMPTY);
}

/// Parses an interpolated item identifier (`{f.name}`, `set_{f.name}`, `with_{f.name}_opt`)
/// as a single `NAME` node strictly inside a `comptime for` associated-item header.
fn interp_name<S: Sink>(p: &mut Parser<'_, S>) {
    let m = p.start();
    while p.at(L_CURLY) || p.at(IDENT) {
        if p.at(L_CURLY) {
            p.bump(L_CURLY);
            p.in_full(|p| {
                expressions::expr(p);
            });
            p.expect_token(R_CURLY);
        } else {
            p.bump(IDENT);
        }
    }
    m.complete(p, NAME);
}

fn name<S: Sink>(p: &mut Parser<'_, S>) {
    name_r(p, TokenSet::EMPTY);
}

fn name_any_identifier<S: Sink>(p: &mut Parser<'_, S>) {
    let m = p.start();
    p.bump_remap_any_ident();
    m.complete(p, NAME);
}

/// An error at a name that is missing; a `}` there is left to close the block around it.
fn err_name<S: Sink>(p: &mut Parser<'_, S>, message: &'static str) {
    if p.at(R_CURLY) {
        p.error(message);
    } else {
        p.err_and_bump(message);
    }
}

fn name_ref<S: Sink>(p: &mut Parser<'_, S>) {
    if p.at(IDENT) {
        let m = p.start();
        p.bump(IDENT);
        m.complete(p, NAME_REF);
    } else {
        err_name(p, "expected identifier");
    }
}

fn name_ref_or_self<S: Sink>(p: &mut Parser<'_, S>) {
    if matches!(p.current(), IDENT | SELF_KW) {
        let m = p.start();
        p.bump_any();
        m.complete(p, NAME_REF);
    } else {
        err_name(p, "expected identifier or `self`");
    }
}

fn name_ref_or_upper_self<S: Sink>(p: &mut Parser<'_, S>) {
    if matches!(p.current(), IDENT | SELF_TYPE_KW) {
        let m = p.start();
        p.bump_any();
        m.complete(p, NAME_REF);
    } else {
        err_name(p, "expected identifier or `Self`");
    }
}

const PATH_NAME_REF_KINDS: TokenSet =
    TokenSet::new(&[IDENT, SELF_KW, SUPER_KW, CRATE_KW, SELF_TYPE_KW]);

fn name_ref_mod_path<S: Sink>(p: &mut Parser<'_, S>) {
    if p.at_ts(PATH_NAME_REF_KINDS) {
        let m = p.start();
        p.bump_any();
        m.complete(p, NAME_REF);
    } else {
        err_name(p, "expected identifier, `self`, `super`, `crate`, or `Self`");
    }
}

const PATH_NAME_REF_OR_INDEX_KINDS: TokenSet =
    PATH_NAME_REF_KINDS.union(TokenSet::new(&[INT_NUMBER]));

fn name_ref_mod_path_or_index<S: Sink>(p: &mut Parser<'_, S>) {
    if p.at_ts(PATH_NAME_REF_OR_INDEX_KINDS) {
        let m = p.start();
        p.bump_any();
        m.complete(p, NAME_REF);
    } else {
        err_name(p, "expected integer, identifier, `self`, `super`, `crate`, or `Self`");
    }
}

fn name_ref_or_index<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(IDENT) || p.at(INT_NUMBER));
    let m = p.start();
    p.bump_any();
    m.complete(p, NAME_REF);
}

fn lifetime<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(LIFETIME_IDENT));
    let m = p.start();
    p.bump(LIFETIME_IDENT);
    m.complete(p, LIFETIME);
}

fn error_block<S: Sink>(p: &mut Parser<'_, S>, message: &'static str) {
    assert!(p.at(L_CURLY));
    let m = p.start();
    p.error(message);
    if p.at_contextual_kw(LAZY_BODY) {
        // The outline token already includes the closing brace.
        p.bump_lazy(BLOCK_EXPR, 1);
    } else {
        p.bump(L_CURLY);
        expressions::expr_block_contents(p);
        p.eat(R_CURLY);
    }
    m.complete(p, ERROR);
}

// test_err top_level_let
// let ref foo: fn() = 1 + 3;
fn error_let_stmt<S: Sink>(p: &mut Parser<'_, S>, message: &'static str) {
    assert!(p.at(LET_KW));
    let m = p.start();
    p.error(message);
    expressions::let_stmt(p, expressions::Semicolon::Optional);
    m.complete(p, ERROR);
}

/// Reports that the parser reached its recursion depth limit and skips the current token (or
/// balanced delimiter group, iteratively in O(1) stack) inside an `ERROR` node so enclosing
/// loops always make forward progress without overflowing the stack.
///
/// `EOF` and `}` are left untouched: every loop inside a nested construct stops on `EOF` or `}`
/// (or breaks when the next token is outside its `FIRST` set, which never includes `}`), allowing
/// enclosing blocks to close cleanly.
fn depth_limit_error<S: Sink>(p: &mut Parser<'_, S>) {
    if matches!(p.current(), EOF | R_CURLY) {
        p.error("recursion limit exceeded");
    } else if matches!(p.current(), L_CURLY | L_PAREN | L_BRACK) {
        let m = p.start();
        p.error("recursion limit exceeded");
        items::token_tree(p);
        m.complete(p, ERROR);
    } else {
        p.err_and_bump("recursion limit exceeded");
    }
}

/// The `parser` passed this is required to at least consume one token if it returns `true`.
/// If the `parser` returns false, parsing will stop. A `{ ... }` list stopped before a `}`
/// closing it takes the tokens up to that `}` as an error: the `}` is the list's, as in
/// rustc's token trees, never a block's around it.
fn delimited<S: Sink>(
    p: &mut Parser<'_, S>,
    bra: SyntaxKind,
    ket: SyntaxKind,
    delim: SyntaxKind,
    unexpected_delim_message: impl Fn() -> String,
    first_set: TokenSet,
    mut parser: impl FnMut(&mut Parser<'_, S>) -> bool,
) {
    let open = p.token_index();
    p.bump(bra);
    while !p.at(ket) && !p.at(EOF) {
        if p.at(delim) {
            // Recover if an argument is missing and only got a delimiter,
            // e.g. `(a, , b)`.

            // Wrap the erroneous delimiter in an error node so that fixup logic gets rid of it.
            // FIXME: Ideally this should be handled in fixup in a structured way, but our list
            // nodes currently have no concept of a missing node between two delimiters.
            // So doing it this way is easier.
            let m = p.start();
            p.error(unexpected_delim_message());
            p.bump(delim);
            m.complete(p, ERROR);
            continue;
        }
        if !parser(p) {
            break;
        }
        if !p.eat(delim) {
            if p.at_ts(first_set) {
                // alloc: error path only, the message names the delimiter
                p.error(format!("expected {delim:?}"));
            } else {
                break;
            }
        }
    }
    if bra == L_CURLY && !p.at(ket) && p.curly_closes(open) {
        let m = p.start();
        p.error("expected R_CURLY");
        while !p.at(EOF) && !p.at(R_CURLY) {
            if matches!(p.current(), L_CURLY | L_PAREN | L_BRACK) {
                items::token_tree(p);
            } else {
                p.bump_any();
            }
        }
        m.complete(p, ERROR);
    }
    p.expect_token(ket);
}
