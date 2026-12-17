#![blaze::spelling_table = "assert macro and zero-literal spellings checked by the token-level assert-instead-of-refinement lint"]
//! `assert-instead-of-refinement` (`blaze::assert_instead_of_refinement`): warns on leading
//! function-entry guard assertions (`assert!(param > 0)`, `assert!(param != 0)`,
//! `assert!(param < bound)`, `assert!(param <= bound)`), suggesting promoting the precondition to
//! a zero-cost pattern/refinement type (`u32 is 1..`, `usize is 0..N`) or `where const { ... }`
//! so checks move to compile time and disappear from hot loops.
//!
//! Carefully skips:
//! - complex multi-clause assertions (`&&`, `||`), method calls (`.len()`, `.is_empty()`), or
//!   function calls inside `assert!(...)`,
//! - assertions on non-parameter locals or assertions appearing after non-assert statements,
//! - test code (`TestBits::ANY`) and `#[allow(blaze::assert_instead_of_refinement)]` /
//!   `#[expect(blaze::assert_instead_of_refinement)]` / `#![allow(blaze::assert_instead_of_refinement)]`.

use crate::engine::K;
use crate::rules::scope_track::is_locally_allowed;
use crate::rules::{Kind, Module, Sink, View, find_fn_parts};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::AssertInsteadOfRefinement,
    template: Template::AssertInsteadOfRefinement,
    name: "assert-instead-of-refinement",
    lint: "assert_instead_of_refinement",
    version: 3,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "assert-instead-of-refinement",
        message: "leading entry-guard `assert!` checks a parameter precondition at runtime: \
                  promote it to a zero-cost pattern/refinement type (`u32 is 1..`, `usize is 0..N`) \
                  or `where const { ... }` so checks move to compile time and disappear from hot \
                  loops",
    }],
};

const ASSERT_INSTEAD_OF_REFINEMENT: u8 = 0;
const MAX_PARAMS: usize = 16;

pub(crate) fn check_at(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize) {
    let Some(tok) = view.tok(i) else { return };
    if tok.in_attr() || tok.after_dot() || tok.after_colons() || !view.is_ident(i, "fn") {
        return;
    }
    if let Some((params_open, params_close, body_open, body_close)) = find_fn_parts(view, i) {
        let mut params = [""; MAX_PARAMS];
        let params_len = collect_param_names(view, params_open + 1, params_close, &mut params);
        if params_len > 0 {
            check_leading_asserts(view, sink, body_open + 1, body_close, &params[..params_len]);
        }
    }
}

/// Collects simple parameter identifier names (`name: Type`, `mut name: Type`) from a `fn`
/// parameter list into `out`, returning the number of names collected.
fn collect_param_names<'u>(view: &View<'u, '_>, from: usize, to: usize, out: &mut [&'u str; MAX_PARAMS]) -> usize {
    let mut count = 0usize;
    let mut cur = from;
    // Bounded: advances `cur` strictly past each comma-separated parameter up to `to`.
    while cur < to && count < MAX_PARAMS {
        // Skip leading outer attributes `#[...]` on the parameter.
        while cur < to && view.punct(cur, b'#') && view.punct(cur + 1, b'[') {
            if let Some(close) = view.closing(cur + 1) {
                cur = close + 1;
            } else {
                return count;
            }
        }
        if cur >= to {
            break;
        }
        // Skip leading `comptime` / `mut` / `ref` modifiers on the parameter pattern.
        let mut pat = cur;
        while pat < to && matches!(view.ident(pat), Some("comptime" | "mut" | "ref")) && !view.punct(pat + 1, b':') {
            pat += 1;
        }
        if let Some(name) = view.ident(pat) {
            if name != "self" && name != "_" && view.punct(pat + 1, b':') && !view.colons(pat + 1) {
                out[count] = name;
                count += 1;
            }
        }
        // Advance past this parameter to the next top-level `,`.
        let mut group = 0u32;
        let mut angles = 0u32;
        // Bounded: advances `cur` strictly forward up to `to`.
        while cur < to {
            if view.punct(cur, b'(') || view.punct(cur, b'[') || view.punct(cur, b'{') {
                group = group.saturating_add(1);
            } else if view.punct(cur, b')') || view.punct(cur, b']') || view.punct(cur, b'}') {
                group = group.saturating_sub(1);
            } else if group == 0 {
                if view.punct(cur, b'<') {
                    angles = angles.saturating_add(1);
                } else if view.punct(cur, b'>') && !(cur > 0 && view.pair(cur - 1, b'-', b'>')) {
                    angles = angles.saturating_sub(1);
                } else if view.punct(cur, b',') && angles == 0 {
                    cur += 1;
                    break;
                }
            }
            cur += 1;
        }
    }
    count
}

/// Checks consecutive leading `assert!(...);` entry guards at the start of a `fn` body.
fn check_leading_asserts(
    view: &View<'_, '_>,
    sink: &mut Sink<'_, '_>,
    from: usize,
    to: usize,
    params: &[&str],
) {
    let mut cur = from;
    // Skip leading inner attributes `#![...]` at the start of the function body.
    // Bounded: advances `cur` strictly past each inner attribute.
    while cur < to && view.punct(cur, b'#') && view.punct(cur + 1, b'!') && view.punct(cur + 2, b'[') {
        if let Some(close) = view.closing(cur + 2) {
            cur = close + 1;
        } else {
            return;
        }
    }

    // Check one or more consecutive leading `assert!(...);` statements.
    // Bounded: advances `cur` strictly past each `assert!(...);` statement up to `to`.
    while cur < to {
        // Skip outer attributes on this statement (`#[allow(...)]`, `#[expect(...)]`, ...).
        while cur < to && view.punct(cur, b'#') && view.punct(cur + 1, b'[') {
            if let Some(close) = view.closing(cur + 1) {
                cur = close + 1;
            } else {
                return;
            }
        }
        if cur >= to {
            break;
        }
        if !view.is_ident(cur, "assert") || !view.punct(cur + 1, b'!') || !view.punct(cur + 2, b'(') {
            break;
        }
        let Some(close_paren) = view.closing(cur + 2) else { break };
        if close_paren >= to {
            break;
        }
        if is_refinable_guard(view, cur + 3, close_paren, params)
            && !is_locally_allowed(view, cur, "assert_instead_of_refinement")
        {
            sink.report(view.span(cur, close_paren), ASSERT_INSTEAD_OF_REFINEMENT);
        }
        // Advance past optional `;` to inspect any immediately following leading guard.
        cur = close_paren + 1;
        if cur < to && view.punct(cur, b';') {
            cur += 1;
        } else {
            break;
        }
    }
}

/// Returns true when tokens `from..to` inside `assert!(...)` match a simple parameter guard:
/// `<param> > 0`, `<param> != 0`, `<param> < <bound>`, or `<param> <= <bound>`
/// (optionally followed by `, <message args>`), with no `&&`, `||`, method calls, or indexing.
fn is_refinable_guard(view: &View<'_, '_>, from: usize, to: usize, params: &[&str]) -> bool {
    if from >= to {
        return false;
    }
    // Find first top-level `,` separating predicate from optional message arguments.
    let mut cond_end = to;
    let mut k = from;
    let mut group = 0u32;
    // Bounded: scans `from..to` once.
    while k < to {
        if view.punct(k, b'(') || view.punct(k, b'[') || view.punct(k, b'{') {
            if group == 0 {
                // Call, index, or block inside the predicate: too complex.
                return false;
            }
            group = group.saturating_add(1);
        } else if view.punct(k, b')') || view.punct(k, b']') || view.punct(k, b'}') {
            group = group.saturating_sub(1);
        } else if group == 0 {
            if view.punct(k, b',') {
                cond_end = k;
                break;
            }
            if view.pair(k, b'&', b'&') || view.pair(k, b'|', b'|') || view.punct(k, b'.') {
                return false;
            }
        }
        k += 1;
    }

    // LHS must be a parameter name.
    let Some(lhs) = view.ident(from) else { return false };
    if !params.contains(&lhs) {
        return false;
    }

    let op = from + 1;
    if op >= cond_end {
        return false;
    }

    // Match `>`, `!=`, `<`, `<=`.
    if view.punct(op, b'>') && !view.pair(op, b'>', b'=') && !view.pair(op, b'>', b'>') {
        // `<param> > 0`
        let rhs = op + 1;
        rhs + 1 == cond_end && is_zero_int_lit(view, rhs)
    } else if view.pair(op, b'!', b'=') {
        // `<param> != 0`
        let rhs = op + 2;
        rhs + 1 == cond_end && is_zero_int_lit(view, rhs)
    } else if view.pair(op, b'<', b'=') {
        // `<param> <= <bound>`
        is_simple_bound(view, op + 2, cond_end)
    } else if view.punct(op, b'<') && !view.pair(op, b'<', b'<') && !view.pair(op, b'<', b'-') {
        // `<param> < <bound>`
        is_simple_bound(view, op + 1, cond_end)
    } else {
        false
    }
}

/// Simple bound RHS: an integer literal (`64`, `1024usize`) or an identifier / simple path (`N`,
/// `Self::MAX_LEN`, `limits::CAP`).
fn is_simple_bound(view: &View<'_, '_>, from: usize, to: usize) -> bool {
    if from >= to {
        return false;
    }
    if from + 1 == to {
        return view.kind(from) == Some(K::Int) || view.ident(from).is_some();
    }
    // Simple `A::B::C` path.
    let mut k = from;
    // Bounded: advances by 3 per `::seg` step up to `to`.
    while k < to {
        if view.ident(k).is_none() {
            return false;
        }
        k += 1;
        if k == to {
            return true;
        }
        if k + 2 >= to || !view.colons(k) {
            return false;
        }
        k += 2;
    }
    false
}

#[inline]
fn is_zero_int_lit(view: &View<'_, '_>, i: usize) -> bool {
    view.kind(i) == Some(K::Int)
        && matches!(
            view.str_at(i),
            "0" | "0u8"
                | "0u16"
                | "0u32"
                | "0u64"
                | "0u128"
                | "0usize"
                | "0i8"
                | "0i16"
                | "0i32"
                | "0i64"
                | "0i128"
                | "0isize"
                | "0_u32"
                | "0_u64"
                | "0_usize"
        )
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, found, message, none};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint};

    const R: Rule = Rule::AssertInsteadOfRefinement;

    #[test]
    fn registration_metadata() {
        assert!(R.name() == "assert-instead-of-refinement");
        assert!(Rule::from_name("assert-instead-of-refinement") == Some(R));
        assert!(R.lint() == Some("assert_instead_of_refinement"));
        assert!(Rule::from_lint("assert_instead_of_refinement") == Some(R));
        assert!(Template::AssertInsteadOfRefinement.rule() == R);
        assert!(!R.typed());
        assert!(crate::pgo::is_perf_rule(R));

        let allow = RootMarks::read("#![allow(blaze::assert_instead_of_refinement)]\nfn f() {}");
        assert!(allow.levels(Step::Suggest.levels()).of(R) == Level::Off);
        let deny = RootMarks::read("#![deny(blaze::assert_instead_of_refinement)]\nfn f() {}");
        assert!(deny.rules(Step::Rust.rules()).runs(R));
        assert!(deny.levels(Step::Rust.levels()).of(R) == Level::Error);
    }

    #[test]
    fn flags_leading_parameter_guard_asserts() {
        let typed = "pub comptime fn array(comptime n: usize) -> type { assert!(n > 0); [u8; n] }";
        assert_eq!(found(R, typed, FILE.in_blaze_edition()), [("assert-instead-of-refinement", "assert!(n > 0)")]);
        let control = "comptime fn array(comptime n: usize) -> type { assert!(other > 0); [u8; n] }";
        assert!(found(R, control, FILE.in_blaze_edition()).is_empty());
        assert!(
            found(R, "fn div(x: u32, d: u32) -> u32 { assert!(d > 0); x / d }", FILE)
                == [("assert-instead-of-refinement", "assert!(d > 0)")]
        );
        assert!(
            found(R, "fn div(x: u32, d: u32) -> u32 { assert!(d != 0, \"non-zero divisor\"); x / d }", FILE)
                == [("assert-instead-of-refinement", "assert!(d != 0, \"non-zero divisor\")")]
        );
        assert!(
            found(R, "fn get<const N: usize>(idx: usize) { assert!(idx < N); }", FILE)
                == [("assert-instead-of-refinement", "assert!(idx < N)")]
        );
        assert!(
            found(R, "fn clamp(n: usize, cap: usize) { assert!(n > 0); assert!(n <= cap); }", FILE)
                == [
                    ("assert-instead-of-refinement", "assert!(n > 0)"),
                    ("assert-instead-of-refinement", "assert!(n <= cap)"),
                ]
        );
        assert!(
            found(R, "impl S { fn at(&self, idx: usize) { assert!(idx < Self::MAX); } }", FILE)
                == [("assert-instead-of-refinement", "assert!(idx < Self::MAX)")]
        );

        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn f(n: u32) -> u32 { assert!(n > 0); n }";
        let only = RuleSet::only(&[R]);
        let mut out = Findings::new_in(alloc);
        assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
        assert!(out.list.len() == 1);
        let msg = message(&only, src, &out, &out.list[0]);
        assert!(msg.as_str().contains("u32 is 1.."), "msg: {}", msg.as_str());
        assert!(msg.as_str().contains("where const"), "msg: {}", msg.as_str());
    }

    #[test]
    fn skips_complex_asserts_non_entry_allows_and_tests() {
        none(
            R,
            &[
                // Multi-clause assertions with `&&` / `||`.
                "fn f(a: u32, b: u32) { assert!(a > 0 && b > 0); }",
                "fn f(a: u32, b: u32) { assert!(a != 0 || b != 0); }",
                // Method calls inside `assert!`.
                "fn f(xs: &[u32], i: usize) { assert!(i < xs.len()); }",
                "fn f(xs: &[u32]) { assert!(!xs.is_empty()); }",
                // Not a parameter (checks a local variable after other work).
                "fn f(x: u32) { let y = x + 1; assert!(y > 0); }",
                // Not a leading guard (appears after another statement).
                "fn f(x: u32) { log(x); assert!(x > 0); }",
                // Already refined via `where const { ... }` with no runtime assert.
                "fn f<const N: usize>(x: usize) where const { N > 0 } { let _ = x; }",
                // Local allows.
                "#[allow(blaze::assert_instead_of_refinement)]\nfn f(n: u32) { assert!(n > 0); }",
                "fn f(n: u32) { #[expect(blaze::assert_instead_of_refinement, reason = \"abi\")] assert!(n > 0); }",
                "fn f(n: u32) { #![allow(blaze::assert_instead_of_refinement)] assert!(n != 0); }",
                "#![allow(blaze::assert_instead_of_refinement)]\nfn f(n: u32) { assert!(n < 64); }",
                // Test code is exempt.
                "#[test]\nfn t() { let n = 1; assert!(n > 0); }",
                "#[cfg(test)]\nmod tests { fn helper(n: u32) { assert!(n > 0); } }",
            ],
        );

        assert!(
            found(R, "fn f(n: u32) { assert!(n > 0); }", Scope::file(TestBits::CFG, false, false)).is_empty()
        );
    }
}
