//! This is the actual "grammar" of the Rust language.
//!
//! Each function in this module and its children corresponds
//! to a production of the formal grammar. Submodules roughly
//! correspond to different *areas* of the grammar. By convention,
//! each submodule starts with `use super::*` import and exports
//! "public" productions via `pub(super)`.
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
//! `crates/syntax/test_data/parser/`, and run `cargo test` once to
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
    SyntaxKind::{self, *},
    T, TokenSet,
    parser::{CompletedMarker, Marker, Parser},
    sink::Sink,
};

pub(crate) mod entry {
    use super::*;

    pub(crate) mod prefix {
        use super::*;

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
        use super::*;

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
                if p.at(T!['}']) {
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
    let res = match node {
        // An edit can turn a cleanup block into a constructor of the same name.
        BLOCK_EXPR if parent == Some(DEFER_EXPR) || parent == Some(ERRDEFER_EXPR) => return None,
        BLOCK_EXPR => expressions::block_expr,
        // A record type's list (`#![blaze::records]`) is read from outside it where it is a
        // generic argument (`types::at_record_type_arg`), so it is never parsed alone.
        RECORD_FIELD_LIST => match parent? {
            RECORD_TYPE => return None,
            _ => items::record_field_list,
        },
        RECORD_EXPR_FIELD_LIST => items::record_expr_field_list,
        VARIANT_LIST => items::variant_list,
        MATCH_ARM_LIST => items::match_arm_list,
        USE_TREE_LIST => items::use_tree_list,
        EXTERN_ITEM_LIST => items::extern_item_list,
        TOKEN_TREE if first_child? == T!['{'] => items::token_tree,
        // Only the impl header tells us if proof items are legal.
        ASSOC_ITEM_LIST if parent == Some(TRAIT) => items::trait_item_list,
        ITEM_LIST => items::item_list,
        _ => return None,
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

const VISIBILITY_FIRST: TokenSet = TokenSet::new(&[T![pub]]);

fn opt_visibility<S: Sink>(p: &mut Parser<'_, S>, in_tuple_field: bool) -> bool {
    if !p.at(T![pub]) {
        return false;
    }

    let m = p.start();
    p.bump(T![pub]);
    opt_visibility_inner(p, in_tuple_field);
    m.complete(p, VISIBILITY);
    true
}

fn opt_visibility_inner<S: Sink>(p: &mut Parser<'_, S>, in_tuple_field: bool) -> bool {
    if !p.at(T!['(']) {
        return false;
    }

    match p.nth(1) {
        // test crate_visibility
        // pub(crate) struct S;
        // pub(self) struct S;
        // pub(super) struct S;

        // test_err crate_visibility_empty_recover
        // pub() struct S;

        // test pub_parens_typepath
        // struct B(pub (super::A));
        // struct B(pub (crate::A,));
        T![crate] | T![self] | T![super] | T![ident] | T![')']
            if p.nth(2) != T![:]
            // If we are in a tuple struct, then the parens following `pub`
            // might be an tuple field, not part of the visibility. So in that
            // case we don't want to consume an identifier.

            // test pub_tuple_field
            // struct MyStruct(pub (u32, u32));
            // struct MyStruct(pub (u32));
            // struct MyStruct(pub ());
            && !(in_tuple_field && matches!(p.nth(1), T![ident] | T![')'])) =>
        {
            let m = p.start();
            p.bump(T!['(']);
            paths::vis_path(p);
            p.expect(T![')']);
            m.complete(p, VISIBILITY_INNER);
            return true;
        }
        // test crate_visibility_in
        // pub(in super::A) struct S;
        // pub(in crate) struct S;
        T![in] => {
            let m = p.start();
            p.bump(T!['(']);
            p.bump(T![in]);
            paths::vis_path(p);
            p.expect(T![')']);
            m.complete(p, VISIBILITY_INNER);
            return true;
        }
        _ => {}
    }
    false
}

fn opt_rename<S: Sink>(p: &mut Parser<'_, S>) {
    if p.at(T![as]) {
        let m = p.start();
        p.bump(T![as]);
        if !p.eat(T![_]) {
            name(p);
        }
        m.complete(p, RENAME);
    }
}

fn abi<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(T![extern]));
    let abi = p.start();
    p.bump(T![extern]);
    p.eat(STRING);
    abi.complete(p, ABI);
}

fn opt_ret_type<S: Sink>(p: &mut Parser<'_, S>) -> bool {
    if p.at(T![->]) {
        let m = p.start();
        p.bump(T![->]);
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
    if p.in_comptime_for() && (p.at(T!['{']) || (p.at(IDENT) && p.nth_at(1, T!['{']))) {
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
    while p.at(T!['{']) || p.at(IDENT) {
        if p.at(T!['{']) {
            p.bump(T!['{']);
            p.in_full(|p| {
                expressions::expr(p);
            });
            p.expect(T!['}']);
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
    if p.at(T!['}']) {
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
    if matches!(p.current(), T![ident] | T![self]) {
        let m = p.start();
        p.bump_any();
        m.complete(p, NAME_REF);
    } else {
        err_name(p, "expected identifier or `self`");
    }
}

fn name_ref_or_upper_self<S: Sink>(p: &mut Parser<'_, S>) {
    if matches!(p.current(), T![ident] | T![Self]) {
        let m = p.start();
        p.bump_any();
        m.complete(p, NAME_REF);
    } else {
        err_name(p, "expected identifier or `Self`");
    }
}

const PATH_NAME_REF_KINDS: TokenSet =
    TokenSet::new(&[IDENT, T![self], T![super], T![crate], T![Self]]);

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
    assert!(p.at(T!['{']));
    let m = p.start();
    p.error(message);
    p.bump(T!['{']);
    expressions::expr_block_contents(p);
    p.eat(T!['}']);
    m.complete(p, ERROR);
}

// test_err top_level_let
// let ref foo: fn() = 1 + 3;
fn error_let_stmt<S: Sink>(p: &mut Parser<'_, S>, message: &'static str) {
    assert!(p.at(T![let]));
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
    match p.current() {
        EOF | T!['}'] => {
            p.error("recursion limit exceeded");
        }
        T!['{'] | T!['('] | T!['['] => {
            let m = p.start();
            p.error("recursion limit exceeded");
            items::token_tree(p);
            m.complete(p, ERROR);
        }
        _ => {
            p.err_and_bump("recursion limit exceeded");
        }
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
    if bra == T!['{'] && !p.at(ket) && p.curly_closes(open) {
        let m = p.start();
        p.error("expected R_CURLY");
        while !p.at(EOF) && !p.at(T!['}']) {
            match p.current() {
                T!['{'] | T!['('] | T!['['] => items::token_tree(p),
                _ => p.bump_any(),
            }
        }
        m.complete(p, ERROR);
    }
    p.expect(ket);
}
