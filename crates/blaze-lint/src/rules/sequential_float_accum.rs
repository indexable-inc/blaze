#![blaze::spelling_table = "float zero-literal and keyword spellings checked by the token-level sequential-float-accum lint"]
//! `sequential-float-accum` (`blaze::sequential_float_accum`): warns on sequential floating-point
//! accumulation (`let mut acc = 0.0; for ... { acc += ...; }` / `while ... { acc += ...; }`),
//! where IEEE-754 left-to-right addition serialization blocks SIMD and GPU tree reductions.
//!
//! Carefully skips:
//! - loops where the accumulator is also read or mutated in a recurrence other than `+=`
//!   (e.g. `acc = acc * 0.9 + x`, `if acc > limit { break; }`, `while acc < 10.0 { acc += step; }`,
//!   `acc += acc * x`),
//! - integer accumulators (`let mut n = 0;`) and non-zero float initializers (`let mut x = 1.0;`),
//! - `for<'a>`, `for const`, `impl Trait for Type`, and nested items (`whole == split`),
//! - test code (`TestBits::ANY`) and `#[allow(blaze::sequential_float_accum)]` /
//!   `#[expect(blaze::sequential_float_accum)]` / `#![allow(blaze::sequential_float_accum)]`.

use crate::engine::K;
use crate::rules::scope_track::{is_locally_allowed, matching_angle_close};
use crate::rules::{Kind, Module, Sink, View, find_loop_body_open, nested_item_end};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::SequentialFloatAccum,
    template: Template::SequentialFloatAccum,
    name: "sequential-float-accum",
    lint: "sequential_float_accum",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "sequential-float-accum",
        message: "sequential float accumulation serializes IEEE-754 left-to-right addition and \
                  blocks SIMD/GPU tree reductions: use `gpu::worklist::reduce_tree` or \
                  `bstd::par::reduce` with an explicit `NumericContract` \
                  (`with numeric(reassociate)`; `#[allow(blaze::sequential_float_accum)]` to silence)",
    }],
    check,
};

const SEQUENTIAL_FLOAT_ACCUM: u8 = 0;

/// Maximum simultaneously tracked float accumulators in one unit (bounded, no heap allocation).
const MAX_ACCS: usize = 32;
/// Maximum tracked nested item (`fn`/`impl`/`trait`/`mod`) brace depths.
const MAX_FN_DEPTH: usize = 32;
/// Maximum deduplicated `+=` hit token indices tracked per unit.
const MAX_REPORTED: usize = 64;

#[derive(Clone, Copy)]
struct FloatAcc<'u> {
    name: &'u str,
    let_idx: usize,
    block_depth: usize,
    fn_depth: usize,
}

impl<'u> FloatAcc<'u> {
    const EMPTY: FloatAcc<'static> = FloatAcc { name: "", let_idx: 0, block_depth: 0, fn_depth: 0 };
}

struct LoopCheckCtx<'u> {
    accs: &'u [FloatAcc<'u>],
    fn_depth: usize,
    while_cond: Option<(usize, usize)>,
    body_open: usize,
    body_close: usize,
}

struct Reported {
    idxs: [usize; MAX_REPORTED],
    len: usize,
}

impl Reported {
    const fn new() -> Reported {
        Reported { idxs: [0; MAX_REPORTED], len: 0 }
    }

    fn contains(&self, idx: usize) -> bool {
        let mut k = 0;
        // Bounded: at most `MAX_REPORTED` entries.
        while k < self.len {
            if self.idxs[k] == idx {
                return true;
            }
            k += 1;
        }
        false
    }

    fn push(&mut self, idx: usize) {
        if self.len < MAX_REPORTED {
            self.idxs[self.len] = idx;
            self.len += 1;
        }
    }
}

pub(crate) fn check(view: &View<'_>, sink: &mut Sink<'_, '_>) {
    let len = view.len();
    let mut accs = [FloatAcc::EMPTY; MAX_ACCS];
    let mut accs_len = 0usize;
    let mut fn_depths = [0usize; MAX_FN_DEPTH];
    let mut fn_depth = 0usize;
    let mut block_depth = 0usize;
    let mut pending_item = false;
    let mut item_group = 0u32;
    let mut reported = Reported::new();

    let mut i = 0usize;
    // Bounded: `i` advances by at least 1 each iteration up to `len`.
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
                    // Skip `const { ... }` inside `where const { ... }`.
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
                // Remove accumulators declared in the closing block (order-independent after swap-remove).
                let mut a = 0;
                // Bounded: at most `MAX_ACCS` entries.
                while a < accs_len {
                    if accs[a].block_depth >= block_depth {
                        accs[a] = accs[accs_len - 1];
                        accs_len -= 1;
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
                    if let Some(name) = parse_zero_float_let(view, i) {
                        // Replace shadowed entry in same scope or push new.
                        let mut updated = false;
                        let mut a = 0;
                        // Bounded: at most `MAX_ACCS` entries.
                        while a < accs_len {
                            if accs[a].fn_depth == fn_depth && accs[a].name == name {
                                accs[a] = FloatAcc { name, let_idx: i, block_depth, fn_depth };
                                updated = true;
                                break;
                            }
                            a += 1;
                        }
                        if !updated && accs_len < MAX_ACCS {
                            accs[accs_len] = FloatAcc { name, let_idx: i, block_depth, fn_depth };
                            accs_len += 1;
                        }
                    } else if let Some(shadowed) = parse_let_binding_name(view, i) {
                        // A non-zero-float rebinding shadows any previous accumulator of the same name.
                        let mut a = 0;
                        // Bounded: at most `MAX_ACCS` entries.
                        while a < accs_len {
                            if accs[a].fn_depth == fn_depth && accs[a].name == shadowed {
                                accs[a] = accs[accs_len - 1];
                                accs_len -= 1;
                            } else {
                                a += 1;
                            }
                        }
                    }
                }
                "for" if !tok.in_impl_hdr()
                    && !view.punct(i + 1, b'<')
                    && !view.is_ident(i + 1, "const") =>
                {
                    if accs_len > 0
                        && let Some(body_open) = find_loop_body_open(view, i + 1)
                        && let Some(body_close) = view.closing(body_open)
                    {
                        let ctx = LoopCheckCtx {
                            accs: &accs[..accs_len],
                            fn_depth,
                            while_cond: None,
                            body_open,
                            body_close,
                        };
                        check_loop(view, sink, &ctx, &mut reported);
                    }
                }
                "while" => {
                    if accs_len > 0
                        && let Some(body_open) = find_loop_body_open(view, i + 1)
                        && let Some(body_close) = view.closing(body_open)
                    {
                        let ctx = LoopCheckCtx {
                            accs: &accs[..accs_len],
                            fn_depth,
                            while_cond: Some((i + 1, body_open)),
                            body_open,
                            body_close,
                        };
                        check_loop(view, sink, &ctx, &mut reported);
                    }
                }
                _ => {}
            },
            _ => {}
        }
        i += 1;
    }
}

/// Checks each active float accumulator at `ctx.fn_depth` against a `for` or `while` loop body.
fn check_loop(
    view: &View<'_>,
    sink: &mut Sink<'_, '_>,
    ctx: &LoopCheckCtx<'_>,
    reported: &mut Reported,
) {
    for acc in ctx.accs {
        if acc.fn_depth != ctx.fn_depth {
            continue;
        }
        // If `while` condition reads the accumulator, it is a data-dependent recurrence.
        if let Some((c_from, c_to)) = ctx.while_cond
            && mentions_ident(view, c_from, c_to, acc.name)
        {
            continue;
        }
        let Some(hit_idx) = pure_plus_eq_in_body(view, ctx.body_open + 1, ctx.body_close, acc.name) else {
            continue;
        };
        if reported.contains(hit_idx) {
            continue;
        }
        if is_locally_allowed(view, acc.let_idx, "sequential_float_accum")
            || is_locally_allowed(view, hit_idx, "sequential_float_accum")
        {
            continue;
        }
        reported.push(hit_idx);
        sink.report(view.span(hit_idx, hit_idx + 2), SEQUENTIAL_FLOAT_ACCUM);
    }
}

/// Returns `Some(first_plus_eq_idx)` when `acc_name` appears at least once in `from..to` (skipping
/// nested items and attributes), and EVERY occurrence is `<acc_name> += ...` with no other reads,
/// mutations, or shadowing of `acc_name`.
fn pure_plus_eq_in_body(view: &View<'_>, from: usize, to: usize, acc_name: &str) -> Option<usize> {
    let mut first_hit: Option<usize> = None;
    let mut k = from;
    // Bounded: `k` strictly increases up to `to`.
    while k < to {
        if let Some(end) = nested_item_end(view, k) {
            k = (end + 1).min(to);
            continue;
        }
        if let Some(tok) = view.tok(k)
            && !tok.in_attr()
            && !tok.after_dot()
            && !tok.after_colons()
            && !tok.is_decl_name()
            && view.is_ident(k, acc_name)
        {
            // Shadowing (`let acc = ...`) or non-`+=` use disqualifies pure reduction.
            let shadowed = k > from && (view.is_ident(k - 1, "let") || view.is_ident(k - 1, "mut"));
            if !shadowed && k + 2 < to && view.pair(k + 1, b'+', b'=') {
                if first_hit.is_none() {
                    first_hit = Some(k);
                }
                k += 3;
                continue;
            }
            return None;
        }
        k += 1;
    }
    first_hit
}

fn mentions_ident(view: &View<'_>, from: usize, to: usize, name: &str) -> bool {
    let mut k = from;
    // Bounded: advances `k` up to `to`.
    while k < to {
        if let Some(tok) = view.tok(k)
            && !tok.in_attr()
            && !tok.after_dot()
            && !tok.after_colons()
            && view.is_ident(k, name)
        {
            return true;
        }
        k += 1;
    }
    false
}

/// Matches `let mut <name> [: <ty>] = <zero_float>;` and returns `<name>`.
fn parse_zero_float_let<'u>(view: &View<'u>, let_idx: usize) -> Option<&'u str> {
    if !view.is_ident(let_idx + 1, "mut") {
        return None;
    }
    let name = view.ident(let_idx + 2)?;
    if name == "_" {
        return None;
    }
    let mut cur = let_idx + 3;
    // Optional type annotation `: <ty>`.
    if view.punct(cur, b':') && !view.colons(cur) {
        cur += 1;
        let len = view.len();
        let mut group = 0u32;
        // Bounded: scans to `=` at depth 0, stopping on `;` / `{` / `}`.
        while cur < len {
            if view.punct(cur, b'<') {
                if let Some(gt) = matching_angle_close(view, cur) {
                    cur = gt + 1;
                    continue;
                }
                return None;
            }
            if view.punct(cur, b'(') || view.punct(cur, b'[') {
                group = group.saturating_add(1);
            } else if view.punct(cur, b')') || view.punct(cur, b']') {
                group = group.checked_sub(1)?;
            } else if group == 0 {
                if view.punct(cur, b'=') && !view.pair(cur, b'=', b'=') {
                    break;
                }
                if view.punct(cur, b';') || view.punct(cur, b'{') || view.punct(cur, b'}') {
                    return None;
                }
            }
            cur += 1;
        }
    }
    if !view.punct(cur, b'=') || view.pair(cur, b'=', b'=') {
        return None;
    }
    let lit_idx = cur + 1;
    if is_zero_float_lit(view, lit_idx) && view.punct(lit_idx + 1, b';') {
        Some(name)
    } else {
        None
    }
}

/// Extracts `<name>` from a simple `let [mut] <name> ...` binding to detect shadowing.
fn parse_let_binding_name<'u>(view: &View<'u>, let_idx: usize) -> Option<&'u str> {
    let idx = if view.is_ident(let_idx + 1, "mut") { let_idx + 2 } else { let_idx + 1 };
    let name = view.ident(idx)?;
    if name == "_" { None } else { Some(name) }
}

#[inline]
fn is_zero_float_lit(view: &View<'_>, i: usize) -> bool {
    view.kind(i) == Some(K::Float)
        && matches!(view.str_at(i), "0.0" | "0.0f32" | "0.0f64" | "0.0_f32" | "0.0_f64")
}

#[cfg(test)]
mod tests {
    use blaze_own::String as OwnString;

    use crate::rules::tests::{FILE, found, none};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint, show_message};

    const R: Rule = Rule::SequentialFloatAccum;

    #[test]
    fn registration_metadata() {
        assert!(R.name() == "sequential-float-accum");
        assert!(Rule::from_name("sequential-float-accum") == Some(R));
        assert!(R.lint() == Some("sequential_float_accum"));
        assert!(Rule::from_lint("sequential_float_accum") == Some(R));
        assert!(Template::SequentialFloatAccum.rule() == R);
        assert!(!R.typed());
        assert!(crate::pgo::is_perf_rule(R));

        let allow = RootMarks::read("#![allow(blaze::sequential_float_accum)]\nfn f() {}");
        assert!(allow.levels(Step::Suggest.levels()).of(R) == Level::Off);
        let deny = RootMarks::read("#![deny(blaze::sequential_float_accum)]\nfn f() {}");
        assert!(deny.rules(Step::Rust.rules()).runs(R));
        assert!(deny.levels(Step::Rust.levels()).of(R) == Level::Error);
    }

    #[test]
    fn flags_sequential_float_accumulators() {
        assert!(
            found(R, "fn sum(xs: &[f32]) -> f32 { let mut acc = 0.0; for &x in xs { acc += x; } acc }", FILE)
                == [("sequential-float-accum", "acc +=")]
        );
        assert!(
            found(R, "fn sum(xs: &[f32]) -> f32 { let mut s = 0.0f32; for &x in xs { s += x * x; } s }", FILE)
                == [("sequential-float-accum", "s +=")]
        );
        assert!(
            found(R, "fn sum(xs: &[f64]) -> f64 { let mut s: f64 = 0.0_f64; while let Some(x) = next(xs) { s += x; } s }", FILE)
                == [("sequential-float-accum", "s +=")]
        );
        assert!(
            found(R, "fn sum(xs: &[f32]) -> f32 { let mut total = 0.0_f32; for &x in xs { if x > 0.0 { total += x; } } total }", FILE)
                == [("sequential-float-accum", "total +=")]
        );
        assert!(
            found(R, "fn sum(xs: &[f64]) -> f64 { let mut s = 0.0f64; for &x in xs { s += x; } s }", FILE)
                == [("sequential-float-accum", "s +=")]
        );

        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn sum(xs: &[f32]) -> f32 { let mut acc = 0.0; for &x in xs { acc += x; } acc }";
        let only = RuleSet::only(&[R]);
        let mut out = Findings::new_in(alloc);
        assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
        assert!(out.list.len() == 1);
        let mut msg = OwnString::new_in(alloc);
        show_message(&only, src, &out, &out.list[0], &mut msg);
        assert!(msg.as_str().contains("IEEE-754"), "msg: {}", msg.as_str());
        assert!(msg.as_str().contains("reduce_tree"), "msg: {}", msg.as_str());
        assert!(msg.as_str().contains("NumericContract"), "msg: {}", msg.as_str());
    }

    #[test]
    fn skips_recurrences_non_zero_integers_allows_and_tests() {
        none(
            R,
            &[
                // Integer accumulator: not IEEE-754 float serialization.
                "fn sum(xs: &[u32]) -> u32 { let mut acc = 0; for &x in xs { acc += x; } acc }",
                // Non-zero initializer.
                "fn prod(xs: &[f32]) -> f32 { let mut acc = 1.0; for &x in xs { acc += x; } acc }",
                // Recurrence reading `acc` inside the loop body.
                "fn ema(xs: &[f32]) -> f32 { let mut acc = 0.0; for &x in xs { acc = acc * 0.9 + x * 0.1; } acc }",
                "fn capped(xs: &[f32]) -> f32 { let mut acc = 0.0; for &x in xs { acc += x; if acc > 10.0 { break; } } acc }",
                "fn self_ref(xs: &[f32]) -> f32 { let mut acc = 0.0f32; for &x in xs { acc += acc * x; } acc }",
                // `while` condition reads `acc`.
                "fn until_limit(step: f32) -> f32 { let mut acc = 0.0; while acc < 10.0 { acc += step; } acc }",
                // Out-of-scope block or shadowed binding.
                "fn scoped(xs: &[f32]) { { let mut acc = 0.0; } let mut acc = 1; for &x in xs { acc += 1; } }",
                // Nested `fn` inside a function does not inherit outer `acc`.
                "fn outer(xs: &[f32]) { let mut acc = 0.0; fn inner(xs: &[u32]) { let mut acc = 0; for &x in xs { acc += x; } } inner(&[]); }",
                // Comptime `for const` is unrolled.
                "fn unroll() { let mut acc = 0.0; for const f in fields_of::<T>() { acc += 1.0; } }",
                // Local allows on fn, let, loop, statement, and inner attr.
                "#[allow(blaze::sequential_float_accum)]\nfn sum(xs: &[f32]) -> f32 { let mut acc = 0.0; for &x in xs { acc += x; } acc }",
                "fn sum(xs: &[f32]) -> f32 { #[allow(blaze::sequential_float_accum)] let mut acc = 0.0; for &x in xs { acc += x; } acc }",
                "fn sum(xs: &[f32]) -> f32 { let mut acc = 0.0; #[expect(blaze::sequential_float_accum, reason = \"bit-exact\")] for &x in xs { acc += x; } acc }",
                "fn sum(xs: &[f32]) -> f32 { let mut acc = 0.0; for &x in xs { #[allow(blaze::sequential_float_accum)] acc += x; } acc }",
                "#![allow(blaze::sequential_float_accum)]\nfn sum(xs: &[f32]) -> f32 { let mut acc = 0.0; for &x in xs { acc += x; } acc }",
                // Test code is exempt.
                "#[test]\nfn t() { let mut acc = 0.0; for &x in &[1.0, 2.0] { acc += x; } }",
                "#[cfg(test)]\nmod tests { fn h(xs: &[f32]) -> f32 { let mut acc = 0.0; for &x in xs { acc += x; } acc } }",
            ],
        );

        assert!(
            found(
                R,
                "fn sum(xs: &[f32]) -> f32 { let mut acc = 0.0; for &x in xs { acc += x; } acc }",
                Scope::file(TestBits::CFG, false, false),
            )
            .is_empty()
        );
    }
}
