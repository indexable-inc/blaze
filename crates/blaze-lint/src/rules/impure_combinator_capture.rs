#![blaze::spelling_table = "functional combinator and mutating method spellings checked by impure-combinator-capture"]
//! `impure-combinator-capture` (`blaze::impure_combinator_capture`): warns when a closure passed
//! to a pure functional combinator (`.map(|...| ...)`, `.filter(|...| ...)`,
//! `.filter_map(|...| ...)`, `.any(|...| ...)`, `.all(|...| ...)`, `.find(|...| ...)`) mutates an
//! outer `let mut` local variable (`outer += ...`, `outer = ...`, `outer.push(...)`,
//! `&mut outer`), breaking purity, iterator fusion, and vectorization.
//!
//! Carefully skips:
//! - pure reads of outer `let mut` variables (`|x| *x > threshold`),
//! - mutations of closure parameters (`|mut x| { x += 1; x }`) or closure-local `let mut`
//!   bindings (`|x| { let mut acc = 0; acc += x; acc }`),
//! - explicitly effectful/accumulating combinators (`.for_each(...)`, `.try_for_each(...)`,
//!   `.inspect(...)`, `.fold(...)`, `.scan(...)`),
//! - nested items (`whole == split`),
//! - test code (`TestBits::ANY`) and `#[allow(blaze::impure_combinator_capture)]` /
//!   `#[expect(blaze::impure_combinator_capture)]` / `#![allow(blaze::impure_combinator_capture)]`.

use crate::engine::K;
use crate::rules::func_scan::{Binding, closure_close, parse_let_binding_name};
use crate::rules::scope_track::{is_locally_allowed, matching_angle_close};
use crate::rules::{Kind, Module, Sink, View, nested_item_end};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::ImpureCombinatorCapture,
    template: Template::ImpureCombinatorCapture,
    name: "impure-combinator-capture",
    lint: "impure_combinator_capture",
    version: 13,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "impure-combinator-capture",
        message: "closure inside a functional combinator mutates an outer `let mut` binding, \
                  breaking purity, iterator fusion, and vectorization: rewrite as a pure expression \
                  with `.fold()` / `.scan()` or make the mutation explicit with `.for_each()`",
    }],
};

const IMPURE_COMBINATOR_CAPTURE: u8 = 0;

pub(super) const PURE_COMBINATORS: [&str; 6] = ["map", "filter", "filter_map", "any", "all", "find"];
const MUTATING_METHODS: [&str; 32] = [
    "push",
    "try_push",
    "pop",
    "push_str",
    "insert",
    "insert_shift",
    "try_insert_shift",
    "remove_shift",
    "remove_swap",
    "remove",
    "clear",
    "extend",
    "append",
    "retain",
    "truncate",
    "drain",
    "swap_remove",
    "set",
    "add",
    "inc",
    "dec",
    "sort",
    "sort_unstable",
    "dedup",
    "reverse",
    "resize",
    "reserve",
    "write",
    "write_str",
    "write_fmt",
    "take",
    "replace",
];

const MAX_CLOSURE_PARAMS: usize = 16;
const MAX_CLOSURE_LOCALS: usize = 32;

pub(super) fn check_combinator_call(
    view: &View<'_, '_>,
    sink: &mut Sink<'_, '_>,
    muts: &[Binding<'_, ()>],
    fn_depth: usize,
    method_idx: usize,
    call_open: usize,
    call_close: usize,
) {
    let mut cur = call_open + 1;
    // A piped receiver may be explicit: xs |> Iterator::map(_, |x| ...).
    if view.is_ident(cur, "_") && view.punct(cur + 1, b',') && !super::scope_track::is_method_at(view, method_idx) {
        cur += 2;
    }
    if cur >= call_close {
        return;
    }
    if view.is_ident(cur, "move") {
        cur += 1;
    }
    if cur >= call_close || !view.punct(cur, b'|') {
        return;
    }
    let pipe_open = cur;
    let Some(pipe_close) = closure_close(view, pipe_open, call_close) else {
        return;
    };

    let mut params = [""; MAX_CLOSURE_PARAMS];
    let mut params_len = 0usize;
    collect_closure_params(view, pipe_open + 1, pipe_close, &mut params, &mut params_len);

    // Determine closure body range (skip optional `-> <ret_ty>` before `{`).
    let mut body_start = pipe_close + 1;
    let body_end;
    if body_start + 2 < call_close && view.pair(body_start, b'-', b'>') {
        let mut scan = body_start + 2;
        // Bounded: advances `scan` up to `call_close`.
        while scan < call_close && !view.punct(scan, b'{') {
            scan += 1;
        }
        if scan >= call_close {
            return;
        }
        body_start = scan;
    }
    if body_start < call_close && view.punct(body_start, b'{') {
        let Some(brace_close) = view.closing(body_start) else {
            return;
        };
        if brace_close >= call_close {
            return;
        }
        body_start += 1;
        body_end = brace_close;
    } else {
        body_end = call_close;
    }

    if let Some((var, hit_start, hit_end)) =
        find_outer_mutation(view, body_start, body_end, muts, fn_depth, method_idx, &params[..params_len])
    {
        if is_locally_allowed(view, var.let_idx, "impure_combinator_capture")
            || is_locally_allowed(view, method_idx, "impure_combinator_capture")
            || is_locally_allowed(view, hit_start, "impure_combinator_capture")
        {
            return;
        }
        sink.report(view.span(hit_start, hit_end), IMPURE_COMBINATOR_CAPTURE);
    }
}

/// Collects binding identifiers from a closure parameter list (`|a, (b, mut c): (u32, u32)|`).
fn collect_closure_params<'u>(
    view: &View<'u, '_>,
    from: usize,
    to: usize,
    out: &mut [&'u str; MAX_CLOSURE_PARAMS],
    out_len: &mut usize,
) {
    let mut in_type = false;
    let mut k = from;
    // Bounded: advances `k` strictly forward up to `to`.
    while k < to {
        let Some(tok) = view.tok(k) else { break };
        if tok.in_attr() {
            k += 1;
            continue;
        }
        match tok.k {
            K::P(b':') if !view.colons(k) => {
                in_type = true;
            }
            K::P(b',') => {
                in_type = false;
            }
            K::P(b'<') if in_type => {
                if let Some(gt) = matching_angle_close(view, k).filter(|&gt| gt < to) {
                    k = gt + 1;
                    continue;
                }
            }
            K::Ident if !in_type && !tok.after_dot() && !tok.after_colons() => {
                let name = view.str_at(k);
                if !matches!(name, "mut" | "ref" | "_") && *out_len < MAX_CLOSURE_PARAMS {
                    out[*out_len] = name;
                    *out_len += 1;
                }
            }
            K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
        }
        k += 1;
    }
}

/// Scans a closure body `from..to` for the first mutation of an active outer `let mut` binding,
/// respecting closure parameters, closure-local `let` declarations, and nested items.
fn find_outer_mutation<'u>(
    view: &View<'u, '_>,
    from: usize,
    to: usize,
    muts: &[Binding<'u, ()>],
    fn_depth: usize,
    method_idx: usize,
    params: &[&str],
) -> Option<(Binding<'u, ()>, usize, usize)> {
    // Stream stores at most 64 active mutable bindings.
    assert!(muts.len() <= 64);
    assert!(params.len() <= 16);
    const { assert!(MAX_CLOSURE_LOCALS <= 64); }
    let mut locals = [""; MAX_CLOSURE_LOCALS];
    let mut locals_len = 0usize;

    let mut k = from;
    // A chain of nested combinators would otherwise revisit the same body
    // at every level. Bound independent probes, keeping nested item jumps cheap.
    for _ in 0..super::MAX_HEADER_STEPS {
        if k >= to {
            break;
        }
        if let Some(end) = nested_item_end(view, k) {
            k = (end + 1).min(to);
            continue;
        }
        let Some(tok) = view.tok(k) else { break };
        if tok.in_attr() || tok.in_comptime() {
            k += 1;
            continue;
        }
        if tok.k == K::Ident && !tok.after_dot() && !tok.after_colons() && !tok.is_decl_name() {
            if view.is_ident(k, "let") {
                if let Some(local_name) = parse_let_binding_name(view, k).filter(|_| locals_len < MAX_CLOSURE_LOCALS) {
                    locals[locals_len] = local_name;
                    locals_len += 1;
                }
                k += 1;
                continue;
            }
            let name = view.str_at(k);
            let shadowed_by_param = params.contains(&name);
            let shadowed_by_local = locals[..locals_len].contains(&name);
            if !shadowed_by_param && !shadowed_by_local {
                if let Some(var) =
                    muts.iter().copied().find(|m| m.fn_depth == fn_depth && m.let_idx < method_idx && m.name == name)
                {
                    if let Some((hit_start, hit_end)) = match_mutation_at(view, k, from, to) {
                        return Some((var, hit_start, hit_end));
                    }
                }
            }
        }
        k += 1;
    }
    None
}

/// Checks if identifier occurrence `k` inside `from..to` is mutated via:
/// - `&mut <var>` / `&uniq <var>`,
/// - `<var>[...][.<field>]* (=|+=|-=|*=|/=|%=||=|&=|^=|<<=|>>=) ...`,
/// - `<var>.<mut_method>(...)`.
fn match_mutation_at(view: &View<'_, '_>, k: usize, from: usize, to: usize) -> Option<(usize, usize)> {
    // 1. `&mut <var>` or `&uniq <var>`.
    if k >= from + 2
        && view.punct(k - 2, b'&')
        && matches!(view.ident(k - 1), Some("mut" | "uniq"))
    {
        return Some((k - 2, k));
    }

    // Walk past optional `[...]` index and `.field` projections to find direct/field assignment
    // or mutating method call.
    let mut cur = k + 1;
    // Bounded: advances `cur` strictly forward up to `to`.
    while cur < to {
        if view.punct(cur, b'[') {
            let close = view.closing(cur)?;
            if close >= to {
                return None;
            }
            cur = close + 1;
            continue;
        }
        if view.punct(cur, b'.') && !view.pair(cur, b'.', b'.') {
            if cur + 2 < to
                && view.punct(cur + 2, b'(')
                && view.ident(cur + 1).is_some_and(|m| MUTATING_METHODS.contains(&m))
            {
                return Some((k, cur + 1));
            }
            // Field access `.field` or `.0` (tuple field).
            if cur + 1 < to && (view.ident(cur + 1).is_some() || view.kind(cur + 1) == Some(K::Int)) {
                cur += 2;
                continue;
            }
        }
        break;
    }

    // 2. Direct or compound assignment (`=`, `+=`, `-=`, `*=`, `/=`, `%=`, `|=`, `&=`, `^=`, `<<=`, `>>=`).
    if cur < to {
        if view.punct(cur, b'=') && !view.pair(cur, b'=', b'=') && !view.pair(cur, b'=', b'>') {
            return Some((k, cur));
        }
        if cur + 1 < to
            && (view.pair(cur, b'+', b'=')
                || view.pair(cur, b'-', b'=')
                || view.pair(cur, b'*', b'=')
                || view.pair(cur, b'/', b'=')
                || view.pair(cur, b'%', b'=')
                || view.pair(cur, b'|', b'=')
                || view.pair(cur, b'&', b'=')
                || view.pair(cur, b'^', b'='))
        {
            return Some((k, cur + 1));
        }
        if cur + 2 < to
            && ((view.pair(cur, b'<', b'<') && view.pair(cur + 1, b'<', b'='))
                || (view.pair(cur, b'>', b'>') && view.pair(cur + 1, b'>', b'=')))
        {
            return Some((k, cur + 2));
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, found, message, none};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint};

    const R: Rule = Rule::ImpureCombinatorCapture;

    #[test]
    fn registration_metadata_and_steps() {
        assert!(R.name() == "impure-combinator-capture");
        assert!(Rule::from_name("impure-combinator-capture") == Some(R));
        assert!(R.lint() == Some("impure_combinator_capture"));
        assert!(Rule::from_lint("impure_combinator_capture") == Some(R));
        assert!(Template::ImpureCombinatorCapture.rule() == R);
        assert!(!R.typed());
        assert!(crate::pgo::is_perf_rule(R));

        assert!(!Step::Rust.rules().runs(R));
        for step in [Step::Suggest, Step::Edition, Step::Strict] {
            assert!(step.rules().runs(R), "{} must run {}", step.name(), R.name());
            assert!(step.levels().of(R) == Level::Advice);
        }
        let allow = RootMarks::read("#![allow(blaze::impure_combinator_capture)]\nfn f() {}");
        assert!(allow.levels(Step::Suggest.levels()).of(R) == Level::Off);
    }

    #[test]
    fn malformed_closure_generics_stop_before_the_next_combinator() {
        use core::fmt::Write;

        let mut text = blaze_own::FixedString::<8192>::new();
        assert!(text.write_str("fn f() { let mut c = 0; xs.map(|x: T").is_ok());
        for _ in 0..2048 {
            assert!(text.write_str("<T").is_ok());
        }
        assert!(text.write_str("| c += 1); xs |> map(|x| { c += 2; x }); }").is_ok());
        assert_eq!(found(R, &text, FILE), [(R.name(), "c +=")]);
    }

    #[test]
    fn piped_combinators_track_the_closure_and_ignore_compile_time_mutations() {
        for src in [
            "fn f(xs: X) { let mut c = 0; xs |> map(|x| { c += 1; x |> g }); }",
            "fn f(xs: X) { let mut c = 0; xs |> Iterator::map(_, move |x| { c += 1; x }); }",
        ] {
            assert_eq!(found(R, src, FILE), [(R.name(), "c +=")], "{src}");
        }
        none(R, &[
            "fn f(xs: X) { let mut c = 0; xs |> map(|mut c| { c += 1; c }); }",
            "fn f(xs: X) { let mut c = 0; xs |> map(|x| x |> f(c)); }",
            "fn f() { comptime { let mut c = 0; xs.map(|x| { c += 1; x }); } }",
            "comptime fn f() -> type { let mut c = 0; xs |> map(|x| { c += 1; x }); T }",
        ]);
    }

    #[test]
    fn flags_outer_mut_mutations_inside_pure_combinators() {
        assert!(
            found(
                R,
                "fn f(xs: &[u32]) -> usize { let mut seen = 0; let _ = xs.iter().map(|&x| { seen += 1; x * 2 }).count(); seen }",
                FILE,
            ) == [("impure-combinator-capture", "seen +=")]
        );
        assert!(
            found(
                R,
                "fn f(xs: &[u32]) -> Vec<u32> { let mut log = Vec::new(); let _ = xs.iter().filter(|&&x| { log.push(x); x > 0 }).count(); log }",
                FILE,
            ) == [("impure-combinator-capture", "log.push")]
        );
        assert!(
            found(
                R,
                "fn f(xs: &[u32]) -> bool { let mut last = 0; xs.iter().any(|&x| { last = x; x == 42 }) }",
                FILE,
            ) == [("impure-combinator-capture", "last =")]
        );
        assert!(
            found(
                R,
                "fn f(xs: &[u32]) -> Option<u32> { let mut st = State::new(); xs.iter().copied().find(|&x| check(&mut st, x)) }",
                FILE,
            ) == [("impure-combinator-capture", "&mut st")]
        );
        assert!(
            found(
                R,
                "fn f(xs: &[u32]) -> bool { let mut hits = 0; xs.iter().all(|&x| { hits += 1; x > 0 }) }",
                FILE,
            ) == [("impure-combinator-capture", "hits +=")]
        );
        assert!(
            found(
                R,
                "fn f(xs: &[u32]) -> usize { let mut dropped = 0; xs.iter().filter_map(|&x| { dropped += 1; Some(x) }).count() }",
                FILE,
            ) == [("impure-combinator-capture", "dropped +=")]
        );

        assert_eq!(
            found(R, "fn f(xs: &[u32]) using alloc: Alloc<'_> { let mut log = bstd::cap::Vec::new(); xs.iter().any(|&x| { log.insert_shift(0, x); x == 0 }) }", FILE),
            [("impure-combinator-capture", "log.insert_shift")]
        );

        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn f(xs: &[u32]) { let mut c = 0; let _ = xs.iter().map(|&x| { c += 1; x }).count(); }";
        let only = RuleSet::only(&[R]);
        let mut out = Findings::new_in(alloc);
        assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
        assert!(out.list.len() == 1);
        let msg = message(&only, src, &out, &out.list[0]);
        assert!(msg.as_str().contains(".fold()"), "msg: {}", msg.as_str());
    }

    #[test]
    fn skips_pure_reads_local_muts_shadowed_params_for_each_allows_and_tests() {
        none(
            R,
            &[
                // Pure read of an outer `let mut` binding.
                "fn f(xs: &[u32]) -> usize { let mut limit = 10; limit += 5; xs.iter().filter(|&&x| x > limit).count() }",
                // Mutating a closure-local `let mut` variable.
                "fn f(xs: &[u32]) -> usize { let mut outer = 0; xs.iter().map(|&x| { let mut acc = 0; acc += x; acc }).count() }",
                // Mutating a closure parameter that shadows an outer `let mut`.
                "fn f(xs: &[u32]) -> usize { let mut x = 0; xs.iter().copied().map(|mut x| { x += 1; x }).count() }",
                // Explicitly effectful combinators (`for_each`, `inspect`, `fold`, `scan`).
                "fn f(xs: &[u32]) -> u32 { let mut sum = 0; xs.iter().for_each(|&x| sum += x); sum }",
                "fn f(xs: &[u32]) -> usize { let mut seen = 0; xs.iter().inspect(|_| seen += 1).count() }",
                // Immutable outer binding shadowed over earlier `let mut`.
                "fn f(xs: &[u32]) -> usize { let mut c = 0; let c = c; xs.iter().filter(|&&x| x == c).count() }",
                // Nested `fn` does not inherit outer `let mut` (`whole == split`).
                "fn outer() { let mut c = 0; fn inner(xs: &[u32]) { let _ = xs.iter().map(|&x| x + 1).count(); } }",
                // Local/crate allows.
                "#[allow(blaze::impure_combinator_capture)]\nfn f(xs: &[u32]) { let mut c = 0; let _ = xs.iter().map(|&x| { c += 1; x }).count(); }",
                "fn f(xs: &[u32]) { #[expect(blaze::impure_combinator_capture)] let mut c = 0; let _ = xs.iter().map(|&x| { c += 1; x }).count(); }",
                "fn f(xs: &[u32]) { let mut c = 0; #[allow(blaze::impure_combinator_capture)] let _ = xs.iter().map(|&x| { c += 1; x }).count(); }",
                "#![allow(blaze::impure_combinator_capture)]\nfn f(xs: &[u32]) { let mut c = 0; let _ = xs.iter().map(|&x| { c += 1; x }).count(); }",
                // Test code exempt.
                "#[test]\nfn t() { let mut c = 0; let _ = [1, 2].iter().map(|&x| { c += 1; x }).count(); assert_eq!(c, 2); }",
                // Malformed input never panics.
                "fn broken(xs: &[u32]) { let mut c = 0; xs.iter().map(|x|",
            ],
        );

        assert!(
            found(
                R,
                "fn f(xs: &[u32]) { let mut c = 0; let _ = xs.iter().map(|&x| { c += 1; x }).count(); }",
                Scope::file(TestBits::CFG, false, false),
            )
            .is_empty()
        );
    }
}
