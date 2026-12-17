//! `string-dispatch` (`blaze::string_dispatch`): detects `match <expr> { ... }` dispatch tables
//! with `>= 5` string-literal arms (`string_arms >= total_arms - total_arms / 4`), pointing to closed
//! enum vocabularies (`bstd::reflect::{EnumMeta, FromKebabStr, FromSnakeStr}` or `bstd::vocab!`).
//!
//! Clean exemptions (zero false positives):
//! - `impl ... FromStr` / `impl ... Parse` blocks,
//! - `fn from_*str` / `fn parse` / `fn parse_*` parser functions,
//! - `#![blaze::spelling_table = ".."]` files,
//! - punctuation/syntax token matches (arms whose string literals contain no alphanumeric chars),
//! - test code (`TestBits::ANY`).

use crate::engine::K;
use crate::rules::fmt_idiom::string_or_bytes_content;
use crate::rules::{Kind, Module, Sink, View};
use crate::sequences::{W_FN, W_IMPL, W_MATCH};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::StringDispatch,
    template: Template::StringDispatch,
    name: "string-dispatch",
    lint: "string_dispatch",
    version: 2,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "string-dispatch",
        message: "string-literal dispatch table (>= 5 arms): replace with an enum via `bstd::reflect::{EnumMeta, FromKebabStr, FromSnakeStr}` or `bstd::vocab!`",
    }],
};

const STRING_DISPATCH: u8 = 0;

/// Minimum string-literal arms before `match <expr> { ... }` is flagged.
const MIN_STRING_ARMS: u32 = 5;

/// Fused single-pass entry point called from `Pass::on_word` on `impl` / `fn` / `match` when
/// `SAW_MATCH && SAW_LIT && !SPELLING_TABLE`. Returns `Some(close + 1)` to skip exempt bodies.
#[inline]
pub(crate) fn check_word(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize, word_id: u16) -> Option<usize> {
    match word_id {
        W_IMPL => {
            if let Some((open, true)) = scan_impl_header(view, i + 1) {
                return Some(view.closing(open)? + 1);
            }
        }
        W_FN => {
            if view.ident(i + 1).is_some_and(is_exempt_parser_fn_name) {
                let open = find_body_open(view, i + 2)?;
                return Some(view.closing(open)? + 1);
            }
        }
        W_MATCH => {
            check_match(view, sink, i);
        }
        _ => {}
    }
    None
}

/// Exempt parser function names (`fn from_*str`, `fn parse`, `fn parse_*`).
fn is_exempt_parser_fn_name(name: &str) -> bool {
    name == "parse"
        || name.starts_with("parse_")
        || (name.starts_with("from_") && name.ends_with("str"))
}

/// Scans an `impl ... {` header starting right after `impl`, returning `(open_brace, exempt)`
/// where `exempt` is `true` for `impl ... FromStr for ...` and `impl ... Parse for ...`.
fn scan_impl_header(view: &View<'_, '_>, start: usize) -> Option<(usize, bool)> {
    let n = view.len();
    let mut k = start;
    // Skip optional `impl<...>` generics.
    if view.punct(k, b'<') {
        k = skip_angle_group(view, k)?;
    }
    let mut last_trait_ident: Option<&str> = None;
    let mut saw_for = false;
    // Bounded: each turn moves `k` forward (brackets/angles jump to their close).
    while k < n {
        if view.punct(k, b'{') {
            let exempt = saw_for && matches!(last_trait_ident, Some("FromStr" | "Parse"));
            return Some((k, exempt));
        }
        if view.punct(k, b';') {
            return None;
        }
        if view.punct(k, b'(') || view.punct(k, b'[') {
            k = view.closing(k)?;
        } else if view.punct(k, b'<') {
            k = skip_angle_group(view, k)?;
            continue;
        } else if !saw_for {
            if view.is_ident(k, "for") {
                saw_for = true;
            } else if let Some(id) = view.ident(k) {
                last_trait_ident = Some(id);
            }
        }
        k += 1;
    }
    None
}

/// Skips a balanced `<...>` generic argument/parameter list starting at `open`, returning the
/// index immediately after the matching `>`.
fn skip_angle_group(view: &View<'_, '_>, open: usize) -> Option<usize> {
    let n = view.len();
    let mut depth = 0usize;
    let mut k = open;
    // Bounded: each turn moves `k` forward.
    while k < n {
        if view.punct(k, b'<') {
            depth += 1;
        } else if view.punct(k, b'>') {
            depth = depth.checked_sub(1)?;
            if depth == 0 {
                return Some(k + 1);
            }
        } else if view.punct(k, b'(') || view.punct(k, b'[') || view.punct(k, b'{') {
            k = view.closing(k)?;
        }
        k += 1;
    }
    None
}

/// Finds the opening `{` of a `fn` body, returning `None` if `;` ends a signature.
fn find_body_open(view: &View<'_, '_>, start: usize) -> Option<usize> {
    let n = view.len();
    let mut k = start;
    // Bounded: each turn moves `k` forward.
    while k < n {
        if view.punct(k, b'{') {
            return Some(k);
        }
        if view.punct(k, b';') {
            return None;
        }
        if view.punct(k, b'(') || view.punct(k, b'[') {
            k = view.closing(k)?;
        }
        k += 1;
    }
    None
}

/// Inspects `match <expr> { ... }` and `<expr>.match { ... }` with `match` at `at`.
fn check_match(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, at: usize) {
    let n = view.len();
    let mut open = at + 1;
    let receiver_end = view.match_receiver_end(at);
    if let Some(last) = receiver_end {
        let receiver = matches!(
            view.kind(last),
            Some(K::Ident | K::Raw | K::Lit | K::Int | K::Float | K::P(b')' | b']' | b'}' | b'?'))
        );
        if !receiver {
            return;
        }
    } else if view.tok(at).is_some_and(|t| t.after_dot()) {
        return;
    }
    // Bounded: each turn moves `open` forward (brackets jump to their close).
    while open < n {
        // The inner suffix owns its arms in `match s.match { ... } { ... }`.
        if view.is_ident(open, "match") && view.match_receiver_end(open).is_some() {
            let Some(end) = view.closing(open + 1) else { return };
            open = end + 1;
            continue;
        }
        if view.punct(open, b'{') {
            break;
        }
        if view.punct(open, b'(') || view.punct(open, b'[') {
            match view.closing(open) {
                Some(close) => open = close,
                None => return,
            }
        }
        if view.punct(open, b';') || view.punct(open, b'}') {
            return;
        }
        open += 1;
    }
    if open >= n || (receiver_end.is_none() && open == at + 1) {
        return;
    }
    let Some(close) = view.closing(open) else { return };

    let mut total_arms = 0u32;
    let mut string_arms = 0u32;
    let mut word_string_arms = 0u32;

    let mut arm_start = open + 1;
    // Bounded: each arm advances `arm_start` strictly forward toward `close`.
    while arm_start < close {
        let Some(arrow) = find_top_level_arrow(view, arm_start, close) else {
            break;
        };
        total_arms += 1;
        match classify_arm_pattern(view, arm_start, arrow) {
            ArmPat::WordString => {
                string_arms += 1;
                word_string_arms += 1;
            }
            ArmPat::PunctString => {
                string_arms += 1;
            }
            ArmPat::Other => {}
        }
        // Advance past the arm body (`arrow + 2 ..`).
        let mut body = arrow + 2;
        if body >= close {
            break;
        }
        if view.punct(body, b'{') {
            let Some(block_end) = view.closing(body) else { break };
            body = block_end + 1;
            if body < close && view.punct(body, b',') {
                body += 1;
            }
        } else {
            // Bounded: scans to the next top-level `,` or `close`.
            while body < close {
                if view.punct(body, b',') {
                    body += 1;
                    break;
                }
                if view.punct(body, b'(') || view.punct(body, b'[') || view.punct(body, b'{') {
                    match view.closing(body) {
                        Some(inner_end) => body = inner_end,
                        None => return,
                    }
                }
                body += 1;
            }
        }
        arm_start = body;
    }

    // Require at least three quarters without multiplying untrusted counts.
    if string_arms >= MIN_STRING_ARMS
        && word_string_arms >= MIN_STRING_ARMS
        && string_arms >= total_arms - total_arms / 4
    {
        sink.report(view.span(at, at), STRING_DISPATCH);
    }
}

/// Finds the first top-level `=>` in `from..to`, skipping balanced brackets.
pub(super) fn find_top_level_arrow(view: &View<'_, '_>, from: usize, to: usize) -> Option<usize> {
    let mut k = from;
    // Bounded: each turn moves `k` forward (brackets jump to their close).
    while k < to {
        if view.pair(k, b'=', b'>') {
            return Some(k);
        }
        if view.punct(k, b'(') || view.punct(k, b'[') || view.punct(k, b'{') {
            k = view.closing(k)?;
        }
        k += 1;
    }
    None
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ArmPat {
    WordString,
    PunctString,
    Other,
}

/// Classifies the pattern tokens in `from..arrow` (stopping at any top-level `if` guard).
/// Matches single or `|`-alternated string / byte-string literals (e.g. `"a" | "b"`).
fn classify_arm_pattern(view: &View<'_, '_>, from: usize, arrow: usize) -> ArmPat {
    let mut k = from;
    // Skip any outer attributes `#[...]` on the match arm.
    while k < arrow && view.punct(k, b'#') && view.punct(k + 1, b'[') {
        let Some(end) = view.closing(k + 1) else { return ArmPat::Other };
        k = end + 1;
    }
    let mut saw_str = false;
    let mut saw_word_char = false;
    // Bounded: each turn moves `k` forward.
    while k < arrow {
        if view.is_ident(k, "if") {
            break;
        }
        if view.punct(k, b'|') && !view.pair(k, b'|', b'|') {
            k += 1;
            continue;
        }
        if view.kind(k) != Some(K::Lit) {
            return ArmPat::Other;
        }
        let Some(content) = string_or_bytes_content(view.str_at(k)) else { return ArmPat::Other };
        saw_str = true;
        if content.bytes().any(|b| b.is_ascii_alphanumeric()) {
            saw_word_char = true;
        }
        k += 1;
    }
    if !saw_str {
        ArmPat::Other
    } else if saw_word_char {
        ArmPat::WordString
    } else {
        ArmPat::PunctString
    }
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, found, kinds, none};
    use crate::{RootMarks, Rule, Scope, TestBits};

    const R: Rule = Rule::StringDispatch;

    #[test]
    fn postfix_dispatch_requires_an_immediate_arm_block() {
        let scope = FILE.in_blaze_edition();
        let src = r#"fn f(s: &str) { s.match { "a" => 1, "b" => 2, "c" => 3, "d" => 4, "e" => 5, _ => 0 } }"#;
        assert_eq!(found(R, src, scope), [("string-dispatch", "match")]);
        let piped = r#"fn f(s: &str) { s |> match { "a" => 1, "b" => 2, "c" => 3, "d" => 4, "e" => 5, _ => 0 } }"#;
        assert_eq!(found(R, piped, scope), [("string-dispatch", "match")]);
        let nested = r#"fn f(s: &str) { match s.match { "a" => 1, "b" => 2, "c" => 3, "d" => 4, "e" => 5, _ => 0 } { _ => 1 } }"#;
        assert_eq!(found(R, nested, scope), [("string-dispatch", "match")]);
        for src in [
            r#"fn parse(s: &str) { s.match { "a" => 1, "b" => 2, "c" => 3, "d" => 4, "e" => 5, _ => 0 } }"#,
            r#"fn f() { s.r#match() { "a" => 1, "b" => 2, "c" => 3, "d" => 4, "e" => 5 } }"#,
            r#"fn f() { s.match() { "a" => 1, "b" => 2, "c" => 3, "d" => 4, "e" => 5 } }"#,
        ] {
            assert!(found(R, src, scope).is_empty());
        }
    }

    #[test]
    fn flags_five_or_more_string_arm_dispatch_tables() {
        let bad = r#"
fn dispatch(mode: &str) -> u32 {
    match mode {
        "fast" => 1,
        "safe" => 2,
        "strict" => 3,
        "release" => 4,
        "debug" | "dev" => 5,
        _ => 0,
    }
}
"#;
        assert_eq!(found(R, bad, FILE), [("string-dispatch", "match")]);

        // Block arms without trailing commas also count accurately.
        let bad_blocks = r#"
fn handle(cmd: &str) -> u32 {
    match cmd {
        "build" => { 1 }
        "check" => { 2 }
        "test" => { 3 }
        "run" => { 4 }
        "clean" => { 5 }
        _ => { 0 }
    }
}
"#;
        assert_eq!(kinds(R, bad_blocks), ["string-dispatch"]);
    }

    #[test]
    fn stays_silent_on_parsers_spelling_tables_punctuation_and_small_matches() {
        none(
            R,
            &[
                // Fewer than 5 string arms.
                r#"fn small(s: &str) -> u32 { match s { "a" => 1, "b" => 2, "c" => 3, "d" => 4, _ => 0 } }"#,
                // Below 3/4 ratio (5 string arms out of 8 total arms: 5*4=20 < 8*3=24).
                r#"fn mixed(s: &str) -> u32 { match s { "a" => 1, "b" => 2, "c" => 3, "d" => 4, "e" => 5, x if x.is_empty() => 6, y if y.len() > 9 => 7, _ => 0 } }"#,
                // Exempt: `impl FromStr` and `impl core::str::FromStr` and `impl Parse`.
                r#"impl core::str::FromStr for Mode { type Err = (); fn decode(s: &str) -> Result<Self, ()> { match s { "a" => Ok(Mode), "b" => Ok(Mode), "c" => Ok(Mode), "d" => Ok(Mode), "e" => Ok(Mode), _ => Err(()) } } }"#,
                r#"impl Parse for Token { fn run(s: &str) -> Option<Self> { match s { "a" => None, "b" => None, "c" => None, "d" => None, "e" => None, _ => None } } }"#,
                // Exempt: `fn from_*str`, `fn parse`, `fn parse_*`.
                r#"fn from_str(s: &str) -> u32 { match s { "a" => 1, "b" => 2, "c" => 3, "d" => 4, "e" => 5, _ => 0 } }"#,
                r#"fn from_kebab_str(s: &str) -> u32 { match s { "a" => 1, "b" => 2, "c" => 3, "d" => 4, "e" => 5, _ => 0 } }"#,
                r#"fn parse_flag(s: &str) -> u32 { match s { "--a" => 1, "--b" => 2, "--c" => 3, "--d" => 4, "--e" => 5, _ => 0 } }"#,
                r#"fn parse(s: &str) -> u32 { match s { "a" => 1, "b" => 2, "c" => 3, "d" => 4, "e" => 5, _ => 0 } }"#,
                // Exempt: punctuation/syntax token match.
                r#"fn lex_op(s: &str) -> u32 { match s { "+" => 1, "-" => 2, "==" => 3, "!=" => 4, "->" => 5, "::" => 6, _ => 0 } }"#,
            ],
        );

        // Exempt: `#![blaze::spelling_table = ".."]`.
        let marked = RootMarks::read("#![blaze::spelling_table = \"language spellings\"]\n");
        let bad = r#"fn f(s: &str) -> u32 { match s { "a" => 1, "b" => 2, "c" => 3, "d" => 4, "e" => 5, _ => 0 } }"#;
        assert!(found(R, bad, marked.scope(FILE)).is_empty());

        // Exempt: test code (`TestBits::ANY`).
        let test_scope = Scope::file(TestBits::CFG, false, false);
        assert!(found(R, bad, test_scope).is_empty());
    }
}
