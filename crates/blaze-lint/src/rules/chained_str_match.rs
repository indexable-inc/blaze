//! `chained-str-match` (`blaze::chained_str_match`): detects `if / else if / else if` chains
//! of `>= 3` branches testing the same target string expression with `.ends_with(...)`,
//! `.starts_with(...)`, `.contains(...)`, or `== "..."`, recommending Blaze's compile-time DFA
//! `match target { re"..." => ..., _ => ... }`.

use crate::engine::K;
use crate::rules::fmt_idiom::string_or_bytes_content;
use crate::rules::scope_track::is_locally_allowed;
use crate::rules::{Kind, Module, Sink, View};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::ChainedStrMatch,
    template: Template::ChainedStrMatch,
    name: "chained-str-match",
    lint: "chained_str_match",
    version: 12,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "chained-str-match",
        message: "chained string `if`/`else if` (>= 3 branches) on the same target: replace with `match <target> { re\"...\" => ..., _ => ... }` for single-pass compile-time DFA matching, dead-arm detection, and exhaustiveness checks",
    }],
};

const CHAINED_STR_MATCH: u8 = 0;

/// Minimum number of same-target string predicate branches before the chain is flagged.
const MIN_BRANCHES: usize = 3;

/// Token-stream entry point called from `Stream::token` on `if` tokens.
pub(crate) fn check_at(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize) {
    // Only inspect the head of an `if / else if / ...` chain so each chain reports once.
    if i > 0 && view.is_ident(i - 1, "else") {
        return;
    }

    let mut cur_if = i;
    let mut target_span: Option<(usize, usize)> = None;
    let mut matched_branches = 0usize;

    // Bounded: every iteration advances `cur_if` strictly past the previous branch's `{ ... }`.
    loop {
        if view.is_ident(cur_if + 1, "let") {
            break;
        }
        let Some(brace_open) = find_branch_body_open(view, cur_if + 1) else {
            break;
        };
        if brace_open <= cur_if + 1 {
            break;
        }

        let Some(branch_target) = extract_str_target(view, cur_if + 1, brace_open) else {
            break;
        };

        match target_span {
            None => {
                target_span = Some(branch_target);
                matched_branches = 1;
            }
            Some(first_target) => {
                if !same_target(view, first_target, branch_target) {
                    break;
                }
                matched_branches += 1;
            }
        }

        let Some(brace_close) = view.closing(brace_open) else {
            break;
        };
        let after = brace_close + 1;
        if view.is_ident(after, "else") && view.is_ident(after + 1, "if") {
            cur_if = after + 1;
        } else {
            break;
        }
    }

    if matched_branches >= MIN_BRANCHES && !is_locally_allowed(view, i, "chained_str_match") {
        sink.report(view.span(i, i), CHAINED_STR_MATCH);
    }
}

/// Scans forward from the first token of an `if` condition to its opening `{`.
fn find_branch_body_open(view: &View<'_, '_>, start: usize) -> Option<usize> {
    let n = view.len();
    let mut k = start;
    // Bounded: each step advances `k` strictly forward (balanced brackets jump to their close).
    while k < n {
        if view.punct(k, b'{') {
            return Some(k);
        }
        // Nested conditions cannot be a simple string predicate. Do not
        // search the same suffix again for a run of unfinished `if`s.
        if view.punct(k, b';') || view.punct(k, b'}') || view.is_ident(k, "if") || view.pair(k, b'=', b'>') {
            return None;
        }
        if view.punct(k, b'(') || view.punct(k, b'[') {
            k = view.closing(k)?;
        }
        k += 1;
    }
    None
}

/// Extracts the target expression token span `(start, end)` if `cond_start..cond_end` consists
/// solely of string predicate test(s) (optionally joined by `||`) on the exact same target.
fn extract_str_target(view: &View<'_, '_>, mut lo: usize, mut hi: usize) -> Option<(usize, usize)> {
    // Strip redundant outer parentheses around the whole condition.
    while lo + 1 < hi && view.punct(lo, b'(') && view.closing(lo) == Some(hi - 1) {
        lo += 1;
        hi -= 1;
    }
    if lo >= hi {
        return None;
    }

    let mut target: Option<(usize, usize)> = None;
    let mut clause_start = lo;
    let mut k = lo;

    // Bounded: scans `lo..hi`, jumping over balanced brackets.
    while k < hi {
        if view.punct(k, b'(') || view.punct(k, b'[') || view.punct(k, b'{') {
            let close = view.closing(k)?;
            if close >= hi {
                return None;
            }
            k = close + 1;
            continue;
        }
        if view.pair(k, b'&', b'&') {
            // Compound `&&` guards cannot be trivially collapsed into a single `re"..."` arm.
            return None;
        }
        if view.pair(k, b'|', b'|') {
            let clause_target = extract_single_clause_target(view, clause_start, k)?;
            match target {
                None => target = Some(clause_target),
                Some(prev) if !same_target(view, prev, clause_target) => return None,
                Some(_) => {}
            }
            k += 2;
            clause_start = k;
            continue;
        }
        k += 1;
    }

    let last_target = extract_single_clause_target(view, clause_start, hi)?;
    match target {
        None => Some(last_target),
        Some(prev) if same_target(view, prev, last_target) => Some(prev),
        Some(_) => None,
    }
}

/// Recognizes one predicate clause:
/// - `<target>.ends_with("...")` / `.starts_with("...")` / `.contains("...")`
/// - `<target> == "..."` / `"..." == <target>`
fn extract_single_clause_target(
    view: &View<'_, '_>,
    mut lo: usize,
    mut hi: usize,
) -> Option<(usize, usize)> {
    while lo + 1 < hi && view.punct(lo, b'(') && view.closing(lo) == Some(hi - 1) {
        lo += 1;
        hi -= 1;
    }
    if lo >= hi {
        return None;
    }

    // Form 1: `<target> == "..."` or `"..." == <target>`
    if let Some(eq_pos) = find_top_level_eq_eq(view, lo, hi) {
        let lhs = (lo, eq_pos);
        let rhs = (eq_pos + 2, hi);
        if is_single_str_lit(view, rhs.0, rhs.1) && is_valid_target(view, lhs.0, lhs.1) {
            return Some(lhs);
        }
        if is_single_str_lit(view, lhs.0, lhs.1) && is_valid_target(view, rhs.0, rhs.1) {
            return Some(rhs);
        }
        return None;
    }

    // Form 2: `<target>.ends_with("...")` / `.starts_with("...")` / `.contains("...")`
    if !view.punct(hi - 1, b')') {
        return None;
    }
    let open_paren = view.opening(hi - 1)?;
    if open_paren < lo + 2 {
        return None;
    }
    let method_idx = open_paren - 1;
    let method = view.ident(method_idx)?;
    if !matches!(method, "ends_with" | "starts_with" | "contains") {
        return None;
    }

    let (target_end, arg) = if view.punct(method_idx - 1, b'.') {
        (method_idx - 1, open_paren + 1)
    } else {
        // `s |> str::starts_with("a")` supplies the receiver as argument
        // zero. An explicit placeholder must occupy that same position.
        let root = if method_idx >= lo + 3 && view.colons(method_idx - 2) && view.is_ident(method_idx - 3, "str") {
            method_idx - 3
        } else {
            method_idx
        };
        if root < lo + 3 || !view.after_pipe(root) {
            return None;
        }
        let first = open_paren + 1;
        let placeholder = view.is_ident(first, "_") && view.punct(first + 1, b',');
        (root - 2, first + 2 * usize::from(placeholder))
    };
    // Argument inside `(...)` must be a single string literal (optional trailing comma).
    let mut arg_hi = hi - 1;
    if arg_hi > open_paren + 1 && view.punct(arg_hi - 1, b',') {
        arg_hi -= 1;
    }
    if !is_single_str_lit(view, arg, arg_hi) {
        return None;
    }

    if is_valid_target(view, lo, target_end) {
        Some((lo, target_end))
    } else {
        None
    }
}

fn find_top_level_eq_eq(view: &View<'_, '_>, lo: usize, hi: usize) -> Option<usize> {
    let mut k = lo;
    while k + 1 < hi {
        if view.punct(k, b'(') || view.punct(k, b'[') || view.punct(k, b'{') {
            k = view.closing(k)? + 1;
            continue;
        }
        if view.pair(k, b'=', b'=') {
            return Some(k);
        }
        k += 1;
    }
    None
}

/// True iff `lo..hi` is a single Rust string literal token (`"..."`, `r"..."`, `r#"..."#`),
/// excluding byte strings, C strings, chars, and numeric literals.
fn is_single_str_lit(view: &View<'_, '_>, lo: usize, hi: usize) -> bool {
    if hi != lo + 1 || view.kind(lo) != Some(K::Lit) {
        return false;
    }
    let raw = view.str_at(lo);
    !raw.starts_with('b') && !raw.starts_with('c') && string_or_bytes_content(raw).is_some()
}

/// True iff `lo..hi` is a simple path/field target (`name`, `req.path`, `self.ext`).
fn is_valid_target(view: &View<'_, '_>, lo: usize, hi: usize) -> bool {
    if lo >= hi {
        return false;
    }
    let mut expect_ident = true;
    let mut k = lo;
    while k < hi {
        if expect_ident {
            if view.ident(k).is_none() {
                return false;
            }
        } else if !view.punct(k, b'.') {
            return false;
        }
        expect_ident = !expect_ident;
        k += 1;
    }
    !expect_ident
}

fn same_target(view: &View<'_, '_>, a: (usize, usize), b: (usize, usize)) -> bool {
    if a.1.saturating_sub(a.0) != b.1.saturating_sub(b.0) {
        return false;
    }
    let len = a.1.saturating_sub(a.0);
    for off in 0..len {
        if view.str_at(a.0 + off) != view.str_at(b.0 + off) {
            return false;
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use crate::Rule;
    use crate::rules::tests::{FILE, found, none};

    #[test]
    fn piped_predicates_require_the_same_receiver() {
        let rule = Rule::ChainedStrMatch;
        let text = r#"fn f(s: &str) {
            if s |> str::starts_with("a") {} else if s |> str::ends_with(_, "b") {} else if s == "c" {}
        }"#;
        assert_eq!(found(rule, text, FILE), [("chained-str-match", "if")]);
        none(rule, &[
            r#"fn f() { if s |> str::starts_with("a") {} else if s |> str::ends_with("b", _) {} else if s == "c" {} }"#,
            r#"fn f() { s.match { "a" => 0, "b" => 1, "c" => 2, _ => 3 } }"#,
            r#"fn f() { stringify!(if s == "a" {} else if s == "b" {} else if s == "c" {}); }"#,
        ]);
    }

    #[test]
    fn flags_three_branch_chained_str_match_and_mixed_predicates() {
        let rule = Rule::ChainedStrMatch;

        // Andrew's `content_type` 3-branch `.ends_with(...)` chain must trigger once.
        let content_type = r#"fn content_type(name: &str) -> &'static str {
            if name.ends_with(".tar.gz") {
                "application/gzip"
            } else if name.ends_with(".gz") {
                "application/gzip"
            } else if name.ends_with(".bzex01") {
                "application/x-blaze-bundle"
            } else {
                "application/octet-stream"
            }
        }"#;
        assert_eq!(found(rule, content_type, FILE), [("chained-str-match", "if")]);

        // Mixed `.starts_with`, `.contains`, `== "..."` on the same field target `req.path`.
        let mixed = r#"fn route(req: &Req) -> u32 {
            if req.path.starts_with("/v1/") {
                1
            } else if req.path.contains("/admin/") {
                2
            } else if req.path == "/health" {
                3
            } else {
                0
            }
        }"#;
        assert_eq!(found(rule, mixed, FILE), [("chained-str-match", "if")]);

        // Reversed equality `"..." == target` and `||` clauses on the same target.
        let or_and_rev = r#"fn classify(ext: &str) -> u32 {
            if ext.ends_with(".tar.gz") || ext.ends_with(".tgz") {
                1
            } else if ".zip" == ext {
                2
            } else if ext.starts_with("raw_") {
                3
            } else {
                0
            }
        }"#;
        assert_eq!(found(rule, or_and_rev, FILE), [("chained-str-match", "if")]);
    }

    #[test]
    fn skips_two_branch_chains_different_targets_and_suppressions() {
        none(Rule::ChainedStrMatch, &[
            // Only 2 branches -> must NOT fire.
            r#"fn two_branches(name: &str) -> &'static str {
                if name.ends_with(".tar.gz") {
                    "tar.gz"
                } else if name.ends_with(".gz") {
                    "gz"
                } else {
                    "other"
                }
            }"#,
            // Different targets -> must NOT fire.
            r#"fn diff_targets(a: &str, b: &str, c: &str) -> u32 {
                if a.ends_with(".gz") { 1 }
                else if b.ends_with(".tar") { 2 }
                else if c.ends_with(".zip") { 3 }
                else { 0 }
            }"#,
            // Dynamic non-literal argument -> must NOT fire.
            r#"fn dynamic_arg(name: &str, ext: &str) -> u32 {
                if name.ends_with(".gz") { 1 }
                else if name.ends_with(ext) { 2 }
                else if name.ends_with(".zip") { 3 }
                else { 0 }
            }"#,
            // Compound `&&` guard -> must NOT fire.
            r#"fn guarded(name: &str, ok: bool) -> u32 {
                if name.ends_with(".gz") && ok { 1 }
                else if name.ends_with(".tar") { 2 }
                else if name.ends_with(".zip") { 3 }
                else { 0 }
            }"#,
            // Local documented `#[expect(...)]` -> must NOT fire.
            r#"#[expect(blaze::chained_str_match, reason = "dynamic policy")]
            fn silenced(name: &str) -> u32 {
                if name.ends_with(".a") { 1 }
                else if name.ends_with(".b") { 2 }
                else if name.ends_with(".c") { 3 }
                else { 0 }
            }"#,
        ]);
    }
}
