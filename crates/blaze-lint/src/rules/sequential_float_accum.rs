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

use blaze_own::{Alloc, DropWith, cap::Vec};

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

#[derive(Clone, Copy)]
struct Reduction<'u> {
    name: &'u str,
    invalid: bool,
    hit: Option<usize>,
}

impl Reduction<'_> {
    const EMPTY: Self = Self { name: "", invalid: false, hit: None };
}

struct Loop<'u> {
    open: usize,
    close: usize,
    in_while: bool,
    skip_to: usize,
    reductions: [Reduction<'u>; MAX_ACCS],
    len: usize,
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

pub(crate) struct Stream<'u> {
    accs: [FloatAcc<'u>; MAX_ACCS],
    accs_len: usize,
    fn_depths: [usize; MAX_FN_DEPTH],
    fn_depth: usize,
    block_depth: usize,
    pending_item: bool,
    item_group: u32,
    reported: Reported,
    loops: Vec<Loop<'u>>,
}

impl<'u> Stream<'u> {
    pub(crate) fn new() -> Self {
        Self {
            accs: [FloatAcc::EMPTY; MAX_ACCS],
            accs_len: 0,
            fn_depths: [0; MAX_FN_DEPTH],
            fn_depth: 0,
            block_depth: 0,
            pending_item: false,
            item_group: 0,
            reported: Reported::new(),
            loops: Vec::new(),
        }
    }

    pub(crate) fn finish(self, alloc: Alloc<'_>) {
        self.loops.drop_with(alloc);
    }

    fn start_loop(&mut self, view: &View<'u, '_>, sink: &mut Sink<'_, '_>, i: usize, in_while: bool) {
        if self.accs_len == 0 {
            return;
        }
        let Some(open) = find_loop_body_open(view, i + 1) else { return };
        let Some(close) = view.closing(open) else { return };
        let mut entry = Loop {
            open, close, in_while, skip_to: 0,
            reductions: [Reduction::EMPTY; MAX_ACCS], len: 0,
        };
        for acc in &self.accs[..self.accs_len] {
            if acc.fn_depth == self.fn_depth
                && !is_locally_allowed(view, acc.let_idx, "sequential_float_accum")
            {
                entry.reductions[entry.len] = Reduction { name: acc.name, ..Reduction::EMPTY };
                entry.len += 1;
            }
        }
        if entry.len > 0 {
            with alloc = sink.alloc {
                self.loops.push(entry);
            }
        }
    }

    fn observe_loops(&mut self, view: &View<'u, '_>, sink: &mut Sink<'_, '_>, i: usize) {
        while self.loops.last().is_some_and(|entry| i >= entry.close) {
            let Some(entry) = self.loops.pop() else { break };
            for reduction in &entry.reductions[..entry.len] {
                if !reduction.invalid && let Some(hit) = reduction.hit
                    && !self.reported.contains(hit)
                    && !is_locally_allowed(view, hit, "sequential_float_accum")
                {
                    self.reported.push(hit);
                    sink.report(view.span(hit, hit + 2), SEQUENTIAL_FLOAT_ACCUM);
                }
            }
        }
        if self.loops.is_empty() || view.ident(i).is_none() {
            return;
        }
        let Some(tok) = view.tok(i) else { return };
        if tok.after_dot() || tok.after_colons() {
            return;
        }
        let nested = nested_item_end(view, i);
        for entry in self.loops.iter_mut() {
            if i >= entry.close {
                continue;
            }
            if i < entry.open {
                if entry.in_while {
                    for reduction in &mut entry.reductions[..entry.len] {
                        reduction.invalid |= view.is_ident(i, reduction.name);
                    }
                }
                continue;
            }
            if i == entry.open || i < entry.skip_to {
                continue;
            }
            if let Some(end) = nested {
                entry.skip_to = end + 1;
                continue;
            }
            for reduction in &mut entry.reductions[..entry.len] {
                if reduction.invalid || tok.is_decl_name() || !view.is_ident(i, reduction.name) {
                    continue;
                }
                let shadowed = i > entry.open + 1 && matches!(view.ident(i - 1), Some("let" | "mut"));
                if !shadowed && i + 2 < entry.close && view.pair(i + 1, b'+', b'=') {
                    if reduction.hit.is_none() {
                        reduction.hit = Some(i);
                    }
                } else {
                    reduction.invalid = true;
                }
            }
        }
    }

    pub(crate) fn token(&mut self, view: &View<'u, '_>, sink: &mut Sink<'_, '_>, i: usize) {
        let Some(tok) = view.tok(i) else { return };
        if tok.in_attr() {
            return;
        }
        self.observe_loops(view, sink, i);
        match tok.k {
            K::P(b'(' | b'[') => {
                if self.pending_item {
                    self.item_group = self.item_group.saturating_add(1);
                }
            }
            K::P(b')' | b']') => {
                if self.pending_item {
                    self.item_group = self.item_group.saturating_sub(1);
                }
            }
            K::P(b';') => {
                if self.pending_item && self.item_group == 0 {
                    self.pending_item = false;
                }
            }
            K::P(b'{') => {
                if self.pending_item && self.item_group == 0 {
                    // Skip `const { ... }` inside `where const { ... }`.
                    if i > 0 && view.is_ident(i - 1, "const") {
                        self.block_depth += 1;
                    } else {
                        self.pending_item = false;
                        self.block_depth += 1;
                        if self.fn_depth < MAX_FN_DEPTH {
                            self.fn_depths[self.fn_depth] = self.block_depth;
                            self.fn_depth += 1;
                        }
                    }
                } else {
                    self.block_depth += 1;
                }
            }
            K::P(b'}') => {
                // Remove accumulators declared in the closing block (order-independent after swap-remove).
                let mut a = 0;
                // Bounded: at most `MAX_ACCS` entries.
                while a < self.accs_len {
                    if self.accs[a].block_depth >= self.block_depth {
                        self.accs[a] = self.accs[self.accs_len - 1];
                        self.accs_len -= 1;
                    } else {
                        a += 1;
                    }
                }
                if self.fn_depth > 0 && self.fn_depths[self.fn_depth - 1] == self.block_depth {
                    self.fn_depth -= 1;
                }
                self.block_depth = self.block_depth.saturating_sub(1);
            }
            K::Ident if !tok.after_dot() && !tok.after_colons() => match view.str_at(i) {
                "fn" if view.ident(i + 1).is_some() => {
                    self.pending_item = true;
                    self.item_group = 0;
                }
                "impl" | "trait" | "mod" => {
                    self.pending_item = true;
                    self.item_group = 0;
                }
                "let" => {
                    if let Some(name) = parse_zero_float_let(view, i) {
                        // Replace shadowed entry in same scope or push new.
                        let mut updated = false;
                        let mut a = 0;
                        // Bounded: at most `MAX_ACCS` entries.
                        while a < self.accs_len {
                            if self.accs[a].fn_depth == self.fn_depth && self.accs[a].name == name {
                                self.accs[a] = FloatAcc { name, let_idx: i, block_depth: self.block_depth, fn_depth: self.fn_depth };
                                updated = true;
                                break;
                            }
                            a += 1;
                        }
                        if !updated && self.accs_len < MAX_ACCS {
                            self.accs[self.accs_len] = FloatAcc { name, let_idx: i, block_depth: self.block_depth, fn_depth: self.fn_depth };
                            self.accs_len += 1;
                        }
                    } else if let Some(shadowed) = parse_let_binding_name(view, i) {
                        // A non-zero-float rebinding shadows any previous accumulator of the same name.
                        let mut a = 0;
                        // Bounded: at most `MAX_ACCS` entries.
                        while a < self.accs_len {
                            if self.accs[a].fn_depth == self.fn_depth && self.accs[a].name == shadowed {
                                self.accs[a] = self.accs[self.accs_len - 1];
                                self.accs_len -= 1;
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
                    self.start_loop(view, sink, i, false);
                }
                "while" => self.start_loop(view, sink, i, true),
                _ => {}
            },
            _ => {}
        }
    }
}


/// Matches `let mut <name> [: <ty>] = <zero_float>;` and returns `<name>`.
fn parse_zero_float_let<'u>(view: &View<'u, '_>, let_idx: usize) -> Option<&'u str> {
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
fn parse_let_binding_name<'u>(view: &View<'u, '_>, let_idx: usize) -> Option<&'u str> {
    let idx = if view.is_ident(let_idx + 1, "mut") { let_idx + 2 } else { let_idx + 1 };
    let name = view.ident(idx)?;
    if name == "_" { None } else { Some(name) }
}

#[inline]
fn is_zero_float_lit(view: &View<'_, '_>, i: usize) -> bool {
    view.kind(i) == Some(K::Float)
        && matches!(view.str_at(i), "0.0" | "0.0f32" | "0.0f64" | "0.0_f32" | "0.0_f64")
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, found, message, none};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint};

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
        let msg = message(&only, src, &out, &out.list[0]);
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
