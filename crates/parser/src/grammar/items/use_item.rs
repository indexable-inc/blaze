use super::*;

// test use_item
// use std::collections;
pub(super) fn use_<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    p.bump(T![use]);
    use_tree(p, true);
    p.expect_token(T![;]);
    m.complete(p, USE);
}

// test use_tree
// use outer::tree::{inner::tree};
fn use_tree<S: Sink>(p: &mut Parser<'_, S>, top_level: bool) -> bool {
    match p.with_depth(|p| use_tree_here(p, top_level)) {
        Some(res) => res,
        None => {
            depth_limit_error(p);
            false
        }
    }
}

fn use_tree_here<S: Sink>(p: &mut Parser<'_, S>, top_level: bool) -> bool {
    let m = p.start();
    if p.at(T![*]) {
        // test use_tree_star
        // use *;
        // use std::{*};
        p.bump(T![*]);
    } else if p.at(T![::]) && p.nth(2) == T![*] {
        // test use_tree_abs_star
        // use ::*;
        // use std::{::*};
        p.bump(T![::]);
        p.bump(T![*]);
    } else if p.at(T!['{']) {
        use_tree_list(p);
    } else if p.at(T![::]) && p.nth(2) == T!['{'] {
        p.bump(T![::]);
        use_tree_list(p);
    } else if paths::is_use_path_start(p) {
        // test use_tree_path
        // use ::std;
        // use std::collections;
        //
        // use self::m;
        // use super::m;
        // use crate::m;
        paths::use_path(p);
        if p.at(T![as]) {
            // test use_tree_alias
            // use std as stdlib;
            // use Trait as _;
            opt_rename(p);
        } else if p.eat(T![::]) {
            if p.at(T![*]) {
                // test use_tree_path_star
                // use std::*;
                p.bump(T![*]);
            } else if p.at(T!['{']) {
                // test use_tree_path_use_tree
                // use std::{collections};
                use_tree_list(p);
            } else {
                p.error("expected `{` or `*`");
            }
        }
    } else {
        m.abandon(p);
        let msg = "expected one of `*`, `::`, `{`, `self`, `super` or an identifier";
        if top_level {
            p.err_recover(msg, ITEM_RECOVERY_SET);
        } else {
            // Consume a token in a nested tree to keep the braces balanced.
            p.err_and_bump(msg);
        }
        return false;
    }
    m.complete(p, USE_TREE);
    true
}

pub(super) const USE_TREE_LIST_RECOVERY_SET: TokenSet =
    TokenSet::new(&[T![;], T![,], T![.], T![ident]]).union(ITEM_RECOVERY_SET);

pub(super) const USE_TREE_LIST_FIRST_SET: TokenSet = TokenSet::new(&[T!['{'], T![ident]]);

// test use_tree_list
// use {a, b, c};
pub(crate) fn use_tree_list<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(T!['{']));
    let m = p.start();

    // test_err use_tree_list_err_recovery
    // use {a;
    // use b;
    // struct T;
    // fn test() {}
    // use {a ,, b};
    delimited(
        p,
        T!['{'],
        T!['}'],
        T![,],
        || "expected use tree".into(),
        USE_TREE_LIST_FIRST_SET,
        |p: &mut Parser<'_, S>| use_tree(p, false) || p.at_ts(USE_TREE_LIST_RECOVERY_SET),
    );

    m.complete(p, USE_TREE_LIST);
}
