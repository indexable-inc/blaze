#![blaze::spelling_table = "Rust's keywords and the accessor names the rule reads: spellings the language and the tree define, not names it resolves"]
//! `blaze::path_by_spelling` (class 5 of docs/v2/plan/design/identity-not-spelling.md): a name's
//! spelling compared to a string literal to decide what the name IS. `name == "format_args"`
//! decides a built-in by how a user can spell it; `matches!(seg, "core" | "std")` decides a
//! crate by its name, which `extern crate x as core` changes; `path.ends_with("::fmt")` a module
//! by its last segment. What the name resolves to (a lang item, a def id, a built-in's id)
//! decides; a spelling the language itself defines (a keyword, a built-in attribute's name, a
//! `cfg` key) is a table in a file marked `#![blaze::spelling_table = "<why>"]`, one counted mark
//! a file, which this rule does not read.
//!
//! The shapes, read from tokens (no types, no resolution; so the operand's NAME decides whether
//! it holds a name, and the rule says less, never more, than a typed one would):
//!
//! - `eq`: `<name> == "lit"`, `<name> != "lit"`, and the mirrored order.
//! - `pattern`: a literal pattern of `matches!(<name>, "a" | "b")`, and a literal arm pattern of
//!   `match <name> { "a" => .. }`.
//! - `method`: `<name>.starts_with("lit")`, `ends_with`, `contains`, `strip_prefix`,
//!   `strip_suffix`.
//! - `table`: a `const` or `static` array of `&str` holding an identifier-like literal: the
//!   same decision written as data (`TABLE.contains(&name)`), so it needs the file mark too.
//!
//! `<name>`: the operand's path or method chain (`seg.ident.as_str()`, `item.name()`,
//! `krate`) has a word one of whose `_`-parts is a name word ([`NAME_PARTS`]), the accessors
//! ([`ACCESSORS`]) passed over. `"lit"`: a plain string literal that is an identifier or a `::`
//! path (`"core"`, `"::fmt"`, `"blaze_"`, `"core::"`), not one of Rust's keywords ([`KEYWORDS`]).
//!
//! False positives, and what to do about them: a file path held in a `path` (`path.starts_with(
//! "src")`) is reported (name it `file`); a comparison that only picks a message's words is
//! reported (it is a decision by spelling all the same: keep the words in the table file).
//! Test code is not read (a test compares names to what it expects).

use crate::rules::{Kind, Module, SPELLING_TABLE, Sink, View};
use crate::sequences::{W_CONST, W_MATCH, W_MATCHES, W_STATIC, WC_MOD_SPELLING_METHOD};
use crate::{Rule, Span, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::PathBySpelling,
    template: Template::PathBySpelling,
    name: "path-by-spelling",
    lint: "path_by_spelling",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[
        Kind { name: "eq", message: "a name compared to its spelling decides what it is: decide by what it resolves to (a lang item, a def id, a built-in's id), or put a language-defined spelling in a `#![blaze::spelling_table = \"..\"]` file" },
        Kind { name: "pattern", message: "a name matched against its spelling decides what it is: match what it resolves to, or put a language-defined spelling in a `#![blaze::spelling_table = \"..\"]` file" },
        Kind { name: "method", message: "a name's text tested for a prefix, suffix or part decides what it is by spelling: decide by what it resolves to" },
        Kind { name: "table", message: "a table of identifier spellings decides names by spelling: it belongs in a file marked `#![blaze::spelling_table = \"<why>\"]`, or the names it holds are resolved instead" },
    ],
    check,
};

const EQ: u8 = 0;
const PATTERN: u8 = 1;
const METHOD: u8 = 2;
const TABLE: u8 = 3;

/// The `_`-parts of a binding or accessor name that say it holds a name.
const NAME_PARTS: [&str; 16] = [
    "name", "names", "ident", "idents", "seg", "segs", "segment", "segments", "path", "paths", "symbol", "symbols", "sym",
    "syms", "krate", "crate",
];

/// Accessors passed over between a name and the comparison (`seg.ident.as_str()`): they give
/// the text of what they are called on, and say nothing of it themselves.
const ACCESSORS: [&str; 7] = ["as_str", "as_ref", "text", "to_string", "deref", "borrow", "as_bytes"];

/// The methods that test a text by spelling.
const METHODS: [&str; 5] = ["starts_with", "ends_with", "contains", "strip_prefix", "strip_suffix"];

/// Rust's keywords (strict, reserved and weak, every edition): spellings the language defines,
/// which a comparison may decide by.
const KEYWORDS: [&str; 58] = [
    "_", "as", "async", "await", "break", "const", "continue", "crate", "dyn", "else", "enum", "extern", "false", "fn",
    "for", "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub", "ref", "return", "self", "Self",
    "static", "struct", "super", "trait", "true", "type", "unsafe", "use", "where", "while", "abstract", "become", "box",
    "do", "final", "macro", "override", "priv", "typeof", "unsized", "virtual", "yield", "try", "gen", "union", "raw",
    "safe", "macro_rules", "uniq",
];

/// Fused single-pass entry point for `==` / `!=` comparisons.
#[inline]
pub(crate) fn check_eq(view: &View<'_>, sink: &mut Sink<'_, '_>, i: usize) {
    comparison(view, sink, i);
}

/// Fused single-pass entry point for spelling keywords and string-test methods.
#[inline]
pub(crate) fn check_word(view: &View<'_>, sink: &mut Sink<'_, '_>, i: usize, word_id: u8, class: u32) {
    match word_id {
        W_MATCHES if view.punct(i + 1, b'!') && view.punct(i + 2, b'(') => matches_call(view, sink, i + 2),
        W_MATCH => match_arms(view, sink, i),
        W_CONST | W_STATIC => table(view, sink, i),
        _ if (class & WC_MOD_SPELLING_METHOD) != 0 && view.punct(i.wrapping_sub(1), b'.') => method(view, sink, i),
        _ => {}
    }
}

fn check(view: &View<'_>, sink: &mut Sink<'_, '_>) {
    if view.marked(SPELLING_TABLE) {
        return;
    }
    let n = view.len();
    let mut i = 0;
    // Bounded: one turn per token.
    while i < n {
        if view.pair(i, b'=', b'=') || view.pair(i, b'!', b'=') {
            comparison(view, sink, i);
        } else if let Some(word) = view.ident(i) {
            match word {
                "matches" if view.punct(i + 1, b'!') && view.punct(i + 2, b'(') => matches_call(view, sink, i + 2),
                "match" => match_arms(view, sink, i),
                "const" | "static" => table(view, sink, i),
                _ if view.punct(i.wrapping_sub(1), b'.') && METHODS.contains(&word) => method(view, sink, i),
                _ => {}
            }
        }
        i += 1;
    }
}

/// `a == b` / `a != b` with the operator's first token at `op`.
fn comparison(view: &View<'_>, sink: &mut Sink<'_, '_>, op: usize) {
    // Not the tail of a longer operator (`<==` is no Rust; a `=` before is another operator).
    if op > 0 && view.touching(op - 1) && matches!(view.kind(op - 1), Some(crate::engine::K::P(b'=' | b'!' | b'<' | b'>'))) {
        return;
    }
    let right = op + 2;
    let site = |lit: usize| Span::new(view.tok(op).map_or(0, |t| t.start), view.tok(lit).map_or(0, |t| t.end));
    if op > 0 && spelled(view, right) && names_a_name(view, op - 1, 0) {
        sink.report(site(right), EQ);
        return;
    }
    if op > 0 && spelled(view, op - 1) && chain_forward_names(view, right) {
        let start = view.tok(op - 1).map_or(0, |t| t.start);
        let end = view.tok(op + 1).map_or(0, |t| t.end);
        sink.report(Span::new(start, end), EQ);
    }
}

/// `matches!(<expr>, <patterns>)`, `open` its `(`.
fn matches_call(view: &View<'_>, sink: &mut Sink<'_, '_>, open: usize) {
    let Some(close) = view.closing(open) else { return };
    let Some(comma) = top_level(view, open + 1, close, b',') else { return };
    if comma == 0 || !names_a_name(view, comma - 1, open + 1) {
        return;
    }
    literal_patterns(view, sink, comma + 1, close);
}

/// `match <scrutinee> { arms }`, `at` the word `match`.
fn match_arms(view: &View<'_>, sink: &mut Sink<'_, '_>, at: usize) {
    // The scrutinee ends at the first `{` outside brackets.
    let mut j = at + 1;
    let n = view.len();
    // Bounded: each turn moves `j` forward (a bracket jumps to its close).
    while j < n {
        if view.punct(j, b'{') {
            break;
        }
        if view.punct(j, b'(') || view.punct(j, b'[') {
            match view.closing(j) {
                Some(close) => j = close,
                None => return,
            }
        }
        if view.punct(j, b';') || view.punct(j, b'}') {
            return;
        }
        j += 1;
    }
    if j >= n || j == at + 1 || !names_a_name(view, j - 1, at + 1) {
        return;
    }
    let Some(close) = view.closing(j) else { return };
    // An arm's pattern starts after the `{` or after the previous arm (its `,`, or its body's
    // `}`); a literal there followed by `=>`, `|` or `if` is a pattern.
    let mut k = j + 1;
    // Bounded: each turn moves `k` forward; a bracket below the arms' depth jumps to its close.
    while k < close {
        let arm_start = view.punct(k - 1, b'{') || view.punct(k - 1, b',') || view.punct(k - 1, b'}') || view.punct(k - 1, b'|');
        if arm_start && spelled(view, k) && pattern_end(view, k + 1) {
            sink.report(view.span(k, k), PATTERN);
        }
        if view.punct(k, b'(') || view.punct(k, b'[') || view.punct(k, b'{') {
            match view.closing(k) {
                Some(inner) => k = inner,
                None => return,
            }
        }
        k += 1;
    }
}

/// Each literal pattern among `from..to` (a `matches!`'s patterns), at the top level.
fn literal_patterns(view: &View<'_>, sink: &mut Sink<'_, '_>, from: usize, to: usize) {
    let mut k = from;
    // Bounded: each turn moves `k` forward; a bracket jumps to its close.
    while k < to {
        let starts = k == from || view.punct(k - 1, b'|');
        if starts && spelled(view, k) && (k + 1 == to || pattern_end(view, k + 1)) {
            sink.report(view.span(k, k), PATTERN);
        }
        if view.punct(k, b'(') || view.punct(k, b'[') || view.punct(k, b'{') {
            match view.closing(k) {
                Some(inner) => k = inner,
                None => return,
            }
        }
        k += 1;
    }
}

/// What may follow a literal pattern: `=>`, `|` (not `||`), `if`, `,`, `)`.
fn pattern_end(view: &View<'_>, at: usize) -> bool {
    view.pair(at, b'=', b'>')
        || (view.punct(at, b'|') && !view.pair(at, b'|', b'|'))
        || view.is_ident(at, "if")
        || view.punct(at, b',')
        || view.punct(at, b')')
}

/// `.<method>("lit")`, `at` the method's name.
fn method(view: &View<'_>, sink: &mut Sink<'_, '_>, at: usize) {
    if !view.punct(at + 1, b'(') || !spelled(view, at + 2) || !view.punct(at + 3, b')') {
        return;
    }
    // The receiver ends before the `.`.
    if at < 2 || !names_a_name(view, at - 2, 0) {
        return;
    }
    sink.report(view.span(at, at + 3), METHOD);
}

/// `const NAME: <type with [ and str> = <init>;` holding an identifier-like literal, `at` the
/// `const` or `static`.
fn table(view: &View<'_>, sink: &mut Sink<'_, '_>, at: usize) {
    let name = at + 1;
    if view.ident(name).is_none() || !view.punct(name + 1, b':') || view.punct(name + 2, b':') {
        return;
    }
    let (mut bracket, mut text) = (false, false);
    let mut j = name + 2;
    let n = view.len();
    // Bounded: each turn moves `j` forward (a bracket to its close: `[(&str, u8); 1]` holds a
    // `;`), to the `=` or `;` that ends the type.
    while j < n && !view.punct(j, b'=') && !view.punct(j, b';') {
        if view.punct(j, b'[') || view.punct(j, b'(') {
            bracket |= view.punct(j, b'[');
            let Some(close) = view.closing(j) else { return };
            text |= (j..close).any(|k| view.is_ident(k, "str"));
            j = close;
        }
        text |= view.is_ident(j, "str");
        j += 1;
    }
    if !(bracket && text) || !view.punct(j, b'=') {
        return;
    }
    let mut k = j + 1;
    // Bounded: each turn moves `k` forward, to the item's `;`.
    while k < n && !view.punct(k, b';') {
        if spelled(view, k) {
            sink.report(view.span(name, name), TABLE);
            return;
        }
        k += 1;
    }
}

/// The first `byte` punctuation in `from..to` outside brackets.
fn top_level(view: &View<'_>, from: usize, to: usize, byte: u8) -> Option<usize> {
    let mut k = from;
    // Bounded: each turn moves `k` forward; a bracket jumps to its close.
    while k < to {
        if view.punct(k, byte) {
            return Some(k);
        }
        if view.punct(k, b'(') || view.punct(k, b'[') || view.punct(k, b'{') {
            k = view.closing(k)?;
        }
        k += 1;
    }
    None
}

/// The literal at `at` spells an identifier or a `::` path, and is not a keyword.
fn spelled(view: &View<'_>, at: usize) -> bool {
    view.plain_string(at).is_some_and(identifier_like)
}

pub(crate) fn identifier_like(text: &str) -> bool {
    let body = text.strip_prefix("::").unwrap_or(text);
    let body = body.strip_suffix("::").unwrap_or(body);
    if body.is_empty() || KEYWORDS.contains(&body) {
        return false;
    }
    body.split("::").all(|segment| {
        let mut bytes = segment.bytes();
        matches!(bytes.next(), Some(b'a'..=b'z' | b'A'..=b'Z' | b'_')) && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
    })
}

/// A word says it holds a name: one of its `_`-parts is a name word.
fn name_word(word: &str) -> bool {
    !ACCESSORS.contains(&word) && word.split('_').any(|part| NAME_PARTS.contains(&part))
}

/// The operand that ends at token `end` (back to `floor` at most) is a path or method chain
/// with a name word in it: `seg.ident.as_str()`, `item.name()`, `self.krate`, `path`.
fn names_a_name(view: &View<'_>, end: usize, floor: usize) -> bool {
    let mut j = end;
    // Bounded: each turn moves `j` back past one link of the chain, to `floor` at most.
    loop {
        if j < floor {
            return false;
        }
        if view.punct(j, b')') {
            // A call: `x.name()` (an accessor or a name-giving method), or `f(..)` (its name).
            let Some(open) = view.opening(j) else { return false };
            if open == 0 || open <= floor {
                return false;
            }
            let Some(word) = view.ident(open - 1) else { return false };
            if name_word(word) {
                return true;
            }
            if open >= 2 && view.punct(open - 2, b'.') && !view.punct(open.wrapping_sub(3), b'.') {
                if open < 3 {
                    return false;
                }
                j = open - 3;
                continue;
            }
            return false;
        }
        let Some(word) = view.ident(j) else { return false };
        if name_word(word) {
            return true;
        }
        if j >= 2 && view.punct(j - 1, b'.') && !view.punct(j - 2, b'.') {
            j -= 2;
            continue;
        }
        if j >= 3 && view.colons(j - 2) {
            j -= 3;
            continue;
        }
        return false;
    }
}

/// The operand that starts at token `start` is a path or method chain with a name word in it
/// (the mirrored order, `"core" == seg.ident.as_str()`).
fn chain_forward_names(view: &View<'_>, start: usize) -> bool {
    let mut j = start;
    let n = view.len();
    // Bounded: each turn moves `j` forward past one link of the chain.
    while j < n {
        let Some(word) = view.ident(j) else { return false };
        if name_word(word) {
            return true;
        }
        if view.punct(j + 1, b'(') {
            match view.closing(j + 1) {
                Some(close) => j = close,
                None => return false,
            }
        }
        if view.punct(j + 1, b'.') && !view.punct(j + 2, b'.') {
            j += 2;
            continue;
        }
        if view.colons(j + 1) {
            j += 3;
            continue;
        }
        return false;
    }
    false
}

#[cfg(test)]
mod tests {
    use crate::Rule;
    use crate::rules::tests::{FILE, found, kinds, none};

    const R: Rule = Rule::PathBySpelling;

    #[test]
    fn eq_by_spelling() {
        assert_eq!(found(R, "fn f() { if name == \"format_args\" {} }", FILE), [("eq", "== \"format_args\"")]);
        assert_eq!(kinds(R, "fn f() { let b = seg.ident.as_str() != \"core\"; }"), ["eq"]);
        assert_eq!(kinds(R, "fn f() { let b = item.name() == \"serde\"; }"), ["eq"]);
        assert_eq!(kinds(R, "fn f() { let b = \"core\" == seg.ident.as_str(); }"), ["eq"]);
        assert_eq!(kinds(R, "fn f() { let b = self.krate == \"std\"; }"), ["eq"]);
        assert_eq!(kinds(R, "fn f() { let b = macro_name == \"core::panic\"; }"), ["eq"]);
        // Accepted controls: the operand names no name; the literal is no identifier; a keyword.
        none(R, &[
            "fn f() { let b = kind == \"format_args\"; }",
            "fn f() { let b = name == \"a b\"; }",
            "fn f() { let b = name == \"\"; }",
            "fn f() { let b = seg == \"self\"; }",
            "fn f() { let b = name.len() == 3; }",
            "fn f() { let b = path == \"Cargo.toml\"; }",
            "fn f() { let b = tok.text() == \"core\"; }",
        ]);
        // Test code is not read: `exempt: TestBits::ANY` in `RULE` (set it to NONE and this
        // flips).
        let test = crate::Scope::file(crate::TestBits::ATTR, false, false);
        assert!(found(R, "fn t() { let b = name == \"core\"; }", test).is_empty());
    }

    #[test]
    fn patterns_by_spelling() {
        assert_eq!(found(R, "fn f() { let b = matches!(seg, \"core\" | \"std\"); }", FILE), [("pattern", "\"core\""), ("pattern", "\"std\"")]);
        assert_eq!(kinds(R, "fn f() { match text_of_name(x) { \"serde\" => 1, \"clap\" | \"thiserror\" => 2, _ => 0 } }"), ["pattern", "pattern", "pattern"]);
        assert_eq!(kinds(R, "fn f() { match krate { \"core\" if x => 1, _ => 0 } }"), ["pattern"]);
        none(R, &[
            "fn f() { let b = matches!(kind, \"core\" | \"std\"); }",
            "fn f() { match op { \"core\" => 1, _ => 0 } }",
            "fn f() { match name { x => \"core\", } }",
            "fn f() { match name { \"a b\" => 1, _ => 0 } }",
        ]);
    }

    #[test]
    fn methods_by_spelling() {
        assert_eq!(found(R, "fn f() { let b = path.ends_with(\"::fmt\"); }", FILE), [("method", "ends_with(\"::fmt\")")]);
        assert_eq!(kinds(R, "fn f() { let b = sym.as_str().starts_with(\"blaze_\"); }"), ["method"]);
        assert_eq!(kinds(R, "fn f() { let b = name.strip_prefix(\"core::\"); }"), ["method"]);
        none(R, &[
            "fn f() { let b = line.starts_with(\"core\"); }",
            "fn f() { let b = path.ends_with(\".rs\"); }",
            "fn f() { let b = name.starts_with(prefix); }",
        ]);
    }

    #[test]
    fn tables_need_the_mark() {
        assert_eq!(found(R, "const BUILTINS: &[&str] = &[\"format_args\", \"concat\"];", FILE), [("table", "BUILTINS")]);
        assert_eq!(kinds(R, "static ROOTS: [(&str, u8); 1] = [(\"core\", 0)];"), ["table"]);
        none(R, &[
            "const WORDS: &[&str] = &[\"two words\", \"a-b\"];",
            "const ONE: &str = \"core\";",
            "const N: [u8; 2] = [1, 2];",
        ]);
        // The named escape: the file mark (with its reason) turns the rule off for the file;
        // without a reason it marks nothing. Removing `SPELLING_TABLE`'s check in `check` flips
        // the first.
        let marked = crate::RootMarks::read("#![blaze::spelling_table = \"Rust's keywords\"]\n");
        let unmarked = crate::RootMarks::read("#![blaze::spelling_table]\n");
        let text = "const BUILTINS: &[&str] = &[\"format_args\"];";
        assert!(found(R, text, marked.scope(FILE)).is_empty());
        assert_eq!(found(R, text, unmarked.scope(FILE)).len(), 1);
        assert_ne!(marked.scope(FILE).key(), FILE.key());
        // A crate root's mark is the root file's alone, while its lint levels reach every file
        // (`RootMarks::inherited` clears the file marks and `join` takes the file's; keep the
        // root's in both and this flips).
        let module = crate::RootMarks::read("fn g() {}\n");
        assert_eq!(found(R, text, marked.inherited().under(module).scope(FILE)).len(), 1);
    }

    #[test]
    fn identifier_like_literals() {
        use super::identifier_like;
        for yes in ["core", "::fmt", "core::", "blaze_", "core::fmt::Debug", "_x"] {
            assert!(identifier_like(yes), "{yes}");
        }
        for no in ["", "::", "a b", "1x", "a-b", "self", "macro_rules", "a::b c", ".rs"] {
            assert!(!identifier_like(no), "{no}");
        }
    }
}
