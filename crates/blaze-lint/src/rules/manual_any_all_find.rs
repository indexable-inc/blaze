#![blaze::spelling_table = "boolean, Option, and control-flow spellings checked by manual-any-all-find"]
//! `manual-any-all-find` (`blaze::manual_any_all_find`): warns on imperative search and
//! predicate-flag loops (`let mut found = false; for ... { if ... { found = true; break; } }`,
//! `let mut ok = true; for ... { if ... { ok = false; break; } }`, and
//! `let mut res = None; for ... { if ... { res = Some(...); break; } }`), suggesting
//! `.iter().any(...)`, `.iter().all(...)`, or `.iter().find(...)` / `.find_map(...)`.
//!
//! Carefully skips:
//! - loops with an `else` branch or extra statements before/after the `if` or inside the `then` block,
//! - conditions or values containing early exits (`return`, `break`, `continue`, `?`, `.await`)
//!   or side-effecting assignments,
//! - indexed slice loops (`for i in 0..xs.len()` indexing by `i`), handled by `indexed_slice_loop`,
//! - `for<'a>`, `for const`, `impl Trait for Type`, and nested items (`whole == split`),
//! - test code (`TestBits::ANY`) and `#[allow(blaze::manual_any_all_find)]` /
//!   `#[expect(blaze::manual_any_all_find)]` / `#![allow(blaze::manual_any_all_find)]`.

use crate::engine::K;
use crate::rules::func_scan::{
    find_for_in_kw, find_stmt_semi, is_for_loop_start, is_indexed_len_loop, parse_let_binding_name,
    range_has_assignment, range_has_early_exit, range_mentions_ident, skip_let_type_to_eq,
};
use crate::rules::scope_track::is_locally_allowed;
use crate::rules::{Kind, Module, Sink, View, find_loop_body_open};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::ManualAnyAllFind,
    template: Template::ManualAnyAllFind,
    name: "manual-any-all-find",
    lint: "manual_any_all_find",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[
        Kind {
            name: "manual-any",
            message: "imperative boolean search loop (`let mut flag = false; for ... { if ... { flag = true; break; } }`): \
                      replace with `.iter().any(|...| ...)` for clearer intent and early-exit fusion \
                      (`#[allow(blaze::manual_any_all_find)]` to silence)",
        },
        Kind {
            name: "manual-all",
            message: "imperative universal-predicate loop (`let mut ok = true; for ... { if ... { ok = false; break; } }`): \
                      replace with `.iter().all(|...| ...)` for clearer intent and early-exit fusion \
                      (`#[allow(blaze::manual_any_all_find)]` to silence)",
        },
        Kind {
            name: "manual-find",
            message: "imperative search loop (`let mut found = None; for ... { if ... { found = Some(...); break; } }`): \
                      replace with `.iter().find(|...| ...)` or `.find_map(|...| ...)` \
                      (`#[allow(blaze::manual_any_all_find)]` to silence)",
        },
    ],
    check,
};

const MANUAL_ANY: u8 = 0;
const MANUAL_ALL: u8 = 1;
const MANUAL_FIND: u8 = 2;

const MAX_VARS: usize = 32;
const MAX_FN_DEPTH: usize = 32;

#[derive(Clone, Copy, PartialEq, Eq)]
enum InitKind {
    False,
    True,
    NoneVal,
}

#[derive(Clone, Copy)]
struct FlagVar<'u> {
    name: &'u str,
    kind: InitKind,
    let_idx: usize,
    block_depth: usize,
    fn_depth: usize,
}

impl<'u> FlagVar<'u> {
    const EMPTY: FlagVar<'static> =
        FlagVar { name: "", kind: InitKind::False, let_idx: 0, block_depth: 0, fn_depth: 0 };
}

pub(crate) fn check(view: &View<'_>, sink: &mut Sink<'_, '_>) {
    let len = view.len();
    let mut vars = [FlagVar::EMPTY; MAX_VARS];
    let mut vars_len = 0usize;
    let mut fn_depths = [0usize; MAX_FN_DEPTH];
    let mut fn_depth = 0usize;
    let mut block_depth = 0usize;
    let mut pending_item = false;
    let mut item_group = 0u32;

    let mut i = 0usize;
    // Bounded: advances `i` by 1 each iteration up to `len`.
    while i < len {
        let Some(tok) = view.tok(i) else { break };
        if tok.in_attr() {
            i += 1;
            continue;
        }
        match tok.k {
            K::P(b'(' | b'[') => {
                if pending_item {
                    item_group = item_group.saturating_add(1);
                }
            }
            K::P(b')' | b']') => {
                if pending_item {
                    item_group = item_group.saturating_sub(1);
                }
            }
            K::P(b';') => {
                if pending_item && item_group == 0 {
                    pending_item = false;
                }
            }
            K::P(b'{') => {
                if pending_item && item_group == 0 {
                    if i > 0 && view.is_ident(i - 1, "const") {
                        block_depth += 1;
                    } else {
                        pending_item = false;
                        block_depth += 1;
                        if fn_depth < MAX_FN_DEPTH {
                            fn_depths[fn_depth] = block_depth;
                            fn_depth += 1;
                        }
                    }
                } else {
                    block_depth += 1;
                }
            }
            K::P(b'}') => {
                let mut a = 0;
                // Bounded: at most `MAX_VARS` entries.
                while a < vars_len {
                    if vars[a].block_depth >= block_depth {
                        vars[a] = vars[vars_len - 1];
                        vars_len -= 1;
                    } else {
                        a += 1;
                    }
                }
                if fn_depth > 0 && fn_depths[fn_depth - 1] == block_depth {
                    fn_depth -= 1;
                }
                block_depth = block_depth.saturating_sub(1);
            }
            K::Ident if !tok.after_dot() && !tok.after_colons() => match view.str_at(i) {
                "fn" if view.ident(i + 1).is_some() => {
                    pending_item = true;
                    item_group = 0;
                }
                "impl" | "trait" | "mod" => {
                    pending_item = true;
                    item_group = 0;
                }
                "let" => {
                    if let Some((name, kind)) = parse_flag_or_none_let(view, i) {
                        let mut updated = false;
                        let mut a = 0;
                        // Bounded: at most `MAX_VARS` entries.
                        while a < vars_len {
                            if vars[a].fn_depth == fn_depth && vars[a].name == name {
                                vars[a] = FlagVar { name, kind, let_idx: i, block_depth, fn_depth };
                                updated = true;
                                break;
                            }
                            a += 1;
                        }
                        if !updated && vars_len < MAX_VARS {
                            vars[vars_len] = FlagVar { name, kind, let_idx: i, block_depth, fn_depth };
                            vars_len += 1;
                        }
                    } else if let Some(shadowed) = parse_let_binding_name(view, i) {
                        let mut a = 0;
                        // Bounded: at most `MAX_VARS` entries.
                        while a < vars_len {
                            if vars[a].fn_depth == fn_depth && vars[a].name == shadowed {
                                vars[a] = vars[vars_len - 1];
                                vars_len -= 1;
                            } else {
                                a += 1;
                            }
                        }
                    }
                }
                "for" if is_for_loop_start(view, i) => {
                    if vars_len > 0
                        && let Some(body_open) = find_loop_body_open(view, i + 1)
                        && let Some(body_close) = view.closing(body_open)
                        && find_for_in_kw(view, i, body_open).is_some()
                        && !is_indexed_len_loop(view, i, body_open, body_close)
                    {
                        check_for_loop(view, sink, &vars[..vars_len], fn_depth, i, body_open, body_close);
                    }
                }
                _ => {}
            },
            _ => {}
        }
        i += 1;
    }
}

fn check_for_loop(
    view: &View<'_>,
    sink: &mut Sink<'_, '_>,
    vars: &[FlagVar<'_>],
    fn_depth: usize,
    for_idx: usize,
    body_open: usize,
    body_close: usize,
) {
    let Some((cond_from, cond_to, then_open, then_close)) = match_sole_if_no_else(view, body_open + 1, body_close)
    else {
        return;
    };
    if range_has_early_exit(view, cond_from, cond_to) || range_has_assignment(view, cond_from, cond_to) {
        return;
    }

    for var in vars {
        if var.fn_depth != fn_depth {
            continue;
        }
        if range_mentions_ident(view, for_idx + 1, body_open, var.name)
            || range_mentions_ident(view, cond_from, cond_to, var.name)
        {
            continue;
        }
        if !matches_then_assign_break(view, then_open + 1, then_close, var.name, var.kind) {
            continue;
        }
        if is_locally_allowed(view, var.let_idx, "manual_any_all_find")
            || is_locally_allowed(view, for_idx, "manual_any_all_find")
        {
            return;
        }
        let kind = match var.kind {
            InitKind::False => MANUAL_ANY,
            InitKind::True => MANUAL_ALL,
            InitKind::NoneVal => MANUAL_FIND,
        };
        sink.report(view.span(for_idx, body_open - 1), kind);
        return;
    }
}

/// Parses `let mut <name> [: <ty>] = false | true | [Option::]None;`.
fn parse_flag_or_none_let<'u>(view: &View<'u>, let_idx: usize) -> Option<(&'u str, InitKind)> {
    if !view.is_ident(let_idx + 1, "mut") {
        return None;
    }
    let name = view.ident(let_idx + 2)?;
    if name == "_" {
        return None;
    }
    let eq = skip_let_type_to_eq(view, let_idx + 3)?;
    let val = eq + 1;
    if view.is_ident(val, "false") && view.punct(val + 1, b';') {
        return Some((name, InitKind::False));
    }
    if view.is_ident(val, "true") && view.punct(val + 1, b';') {
        return Some((name, InitKind::True));
    }
    if view.is_ident(val, "None") && view.punct(val + 1, b';') {
        return Some((name, InitKind::NoneVal));
    }
    if view.is_ident(val, "Option")
        && view.colons(val + 1)
        && view.is_ident(val + 3, "None")
        && view.punct(val + 4, b';')
    {
        return Some((name, InitKind::NoneVal));
    }
    None
}

/// Matches a loop body `from..to` that consists solely of `if <cond> { <then> }` (no `else` branch,
/// optional trailing `;`). Returns `(check_expr_from, check_expr_to, then_open, then_close)`,
/// handling both `if <cond>` and `if let <pat> = <expr>`.
fn match_sole_if_no_else(view: &View<'_>, from: usize, to: usize) -> Option<(usize, usize, usize, usize)> {
    if from >= to || !view.is_ident(from, "if") {
        return None;
    }
    let then_open = find_loop_body_open(view, from + 1)?;
    if then_open >= to {
        return None;
    }
    let then_close = view.closing(then_open)?;
    if then_close >= to {
        return None;
    }
    // Nothing may follow `}` except an optional `;` (no `else`, no extra statements).
    let mut after = then_close + 1;
    if after < to && view.punct(after, b';') {
        after += 1;
    }
    if after != to {
        return None;
    }
    // For `if let <pat> = <expr>`, check expression side `<expr>` after `=`.
    if view.is_ident(from + 1, "let") {
        let mut cur = from + 2;
        // Bounded: scans pattern to top-level `=` before `then_open`.
        while cur < then_open {
            if let Some(tok) = view.tok(cur) {
                match tok.k {
                    K::P(b'(' | b'[' | b'{') => {
                        let close = view.closing(cur)?;
                        if close >= then_open {
                            return None;
                        }
                        cur = close + 1;
                        continue;
                    }
                    K::P(b'=') if !view.pair(cur, b'=', b'=') && !view.pair(cur, b'=', b'>') => {
                        return Some((cur + 1, then_open, then_open, then_close));
                    }
                    _ => {}
                }
            }
            cur += 1;
        }
        return None;
    }
    Some((from + 1, then_open, then_open, then_close))
}

/// Matches `<then_from..then_to>` consisting solely of `<name> = <flipped>; break[;]` (with no
/// break label or break value).
fn matches_then_assign_break(
    view: &View<'_>,
    from: usize,
    to: usize,
    name: &str,
    kind: InitKind,
) -> bool {
    if from + 4 >= to || !view.is_ident(from, name) {
        return false;
    }
    if !view.punct(from + 1, b'=') || view.pair(from + 1, b'=', b'=') || view.pair(from + 1, b'=', b'>') {
        return false;
    }
    let rhs_from = from + 2;
    let Some(semi) = find_stmt_semi(view, rhs_from, to) else {
        return false;
    };
    let rhs_ok = match kind {
        InitKind::False => rhs_from + 1 == semi && view.is_ident(rhs_from, "true"),
        InitKind::True => rhs_from + 1 == semi && view.is_ident(rhs_from, "false"),
        InitKind::NoneVal => matches_some_value(view, rhs_from, semi, name),
    };
    if !rhs_ok {
        return false;
    }
    let brk = semi + 1;
    if brk >= to || !view.is_ident(brk, "break") {
        return false;
    }
    let mut after = brk + 1;
    if after < to && view.punct(after, b';') {
        after += 1;
    }
    after == to
}

/// Matches `Some(<inner>)` or `Option::Some(<inner>)` across `from..to` with pure `<inner>`.
fn matches_some_value(view: &View<'_>, from: usize, to: usize, var_name: &str) -> bool {
    let mut cur = from;
    if cur + 3 < to && view.is_ident(cur, "Option") && view.colons(cur + 1) {
        cur += 3;
    }
    if cur + 2 >= to || !view.is_ident(cur, "Some") || !view.punct(cur + 1, b'(') {
        return false;
    }
    let Some(close) = view.closing(cur + 1) else {
        return false;
    };
    if close + 1 != to || close <= cur + 2 {
        return false;
    }
    !range_has_early_exit(view, cur + 2, close)
        && !range_has_assignment(view, cur + 2, close)
        && !range_mentions_ident(view, cur + 2, close, var_name)
}

#[cfg(test)]
mod tests {
    use blaze_own::String as OwnString;

    use crate::rules::tests::{FILE, found, none};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint, show_message};

    const R: Rule = Rule::ManualAnyAllFind;

    #[test]
    fn registration_metadata_and_steps() {
        assert!(R.name() == "manual-any-all-find");
        assert!(Rule::from_name("manual-any-all-find") == Some(R));
        assert!(R.lint() == Some("manual_any_all_find"));
        assert!(Rule::from_lint("manual_any_all_find") == Some(R));
        assert!(Template::ManualAnyAllFind.rule() == R);
        assert!(!R.typed());
        assert!(crate::pgo::is_perf_rule(R));

        assert!(!Step::Rust.rules().runs(R));
        for step in [Step::Suggest, Step::Edition, Step::Strict] {
            assert!(step.rules().runs(R), "{} must run {}", step.name(), R.name());
            assert!(step.levels().of(R) == Level::Advice);
        }
        let allow = RootMarks::read("#![allow(blaze::manual_any_all_find)]\nfn f() {}");
        assert!(allow.levels(Step::Suggest.levels()).of(R) == Level::Off);
        let deny = RootMarks::read("#![deny(blaze::manual_any_all_find)]\nfn f() {}");
        assert!(deny.rules(Step::Rust.rules()).runs(R));
        assert!(deny.levels(Step::Rust.levels()).of(R) == Level::Error);
    }

    #[test]
    fn flags_manual_any_all_and_find_loops() {
        assert!(
            found(
                R,
                "fn has_zero(xs: &[u32]) -> bool { let mut found = false; for &x in xs { if x == 0 { found = true; break; } } found }",
                FILE,
            ) == [("manual-any", "for &x in xs")]
        );
        assert!(
            found(
                R,
                "fn all_pos(xs: &[i32]) -> bool { let mut ok: bool = true; for &x in xs { if x <= 0 { ok = false; break; } } ok }",
                FILE,
            ) == [("manual-all", "for &x in xs")]
        );
        assert!(
            found(
                R,
                "fn first_even(xs: &[u32]) -> Option<u32> { let mut res = None; for &x in xs { if x % 2 == 0 { res = Some(x); break; } } res }",
                FILE,
            ) == [("manual-find", "for &x in xs")]
        );
        assert!(
            found(
                R,
                "fn first_parsed(xs: &[&str]) -> Option<u32> { let mut out: Option<u32> = Option::None; for s in xs { if let Some(v) = parse(s) { out = Option::Some(v); break; } } out }",
                FILE,
            ) == [("manual-find", "for s in xs")]
        );

        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn f(xs: &[u32]) -> bool { let mut found = false; for &x in xs { if x == 0 { found = true; break; } } found }";
        let only = RuleSet::only(&[R]);
        let mut out = Findings::new_in(alloc);
        assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
        assert!(out.list.len() == 1);
        let mut msg = OwnString::new_in(alloc);
        show_message(&only, src, &out, &out.list[0], &mut msg);
        assert!(msg.as_str().contains(".iter().any("), "msg: {}", msg.as_str());
    }

    #[test]
    fn skips_complex_side_effects_early_returns_indexed_loops_allows_and_tests() {
        none(
            R,
            &[
                // Extra side effect inside `then` block.
                "fn f(xs: &[u32], hits: &mut u32) -> bool { let mut found = false; for &x in xs { if x == 0 { *hits += 1; found = true; break; } } found }",
                // `else` branch present.
                "fn f(xs: &[u32]) -> bool { let mut found = false; for &x in xs { if x == 0 { found = true; break; } else { log(x); } } found }",
                // Extra statement in loop body before `if`.
                "fn f(xs: &[u32]) -> bool { let mut found = false; for &x in xs { log(x); if x == 0 { found = true; break; } } found }",
                // Early return / `?` inside condition.
                "fn f(xs: &[u32]) -> Result<bool, E> { let mut found = false; for &x in xs { if check(x)? { found = true; break; } } Ok(found) }",
                // No `break` (finds LAST matching element, not FIRST).
                "fn last_even(xs: &[u32]) -> Option<u32> { let mut res = None; for &x in xs { if x % 2 == 0 { res = Some(x); } } res }",
                // Labeled break to outer loop.
                "fn f(xss: &[&[u32]]) -> bool { let mut found = false; 'outer: for xs in xss { for &x in *xs { if x == 0 { found = true; break 'outer; } } } found }",
                // Indexed slice loop is handled by `indexed_slice_loop` (zero overlap).
                "fn f(xs: &[u32]) -> bool { let mut found = false; for i in 0..xs.len() { if xs[i] == 0 { found = true; break; } } found }",
                // Shadowed binding or nested `fn` (`whole == split`).
                "fn outer(xs: &[u32]) { let mut found = false; fn inner(xs: &[u32]) { let mut other = 0; for &x in xs { if x == 0 { other = 1; break; } } } }",
                // Comptime `for const`.
                "fn f() -> bool { let mut found = false; for const f in fields_of::<T>() { if check(f) { found = true; break; } } found }",
                // Local / crate allows.
                "#[allow(blaze::manual_any_all_find)]\nfn f(xs: &[u32]) -> bool { let mut found = false; for &x in xs { if x == 0 { found = true; break; } } found }",
                "fn f(xs: &[u32]) -> bool { #[expect(blaze::manual_any_all_find)] let mut found = false; for &x in xs { if x == 0 { found = true; break; } } found }",
                "fn f(xs: &[u32]) -> bool { let mut found = false; #[allow(blaze::manual_any_all_find)] for &x in xs { if x == 0 { found = true; break; } } found }",
                "#![allow(blaze::manual_any_all_find)]\nfn f(xs: &[u32]) -> bool { let mut found = false; for &x in xs { if x == 0 { found = true; break; } } found }",
                // Test code exempt.
                "#[test]\nfn t() { let mut found = false; for &x in &[0, 1] { if x == 0 { found = true; break; } } assert!(found); }",
                // Partial/malformed syntax must never panic.
                "fn broken(xs: &[u32]) { let mut found = false; for &x in xs { if x == 0 { found = true; break;",
            ],
        );

        assert!(
            found(
                R,
                "fn f(xs: &[u32]) -> bool { let mut found = false; for &x in xs { if x == 0 { found = true; break; } } found }",
                Scope::file(TestBits::CFG, false, false),
            )
            .is_empty()
        );
    }
}
