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
use crate::rules::func_scan::{is_for_loop_start, parse_let_binding_name, skip_let_type_to_eq};
use crate::rules::scope_track::is_locally_allowed;
use crate::rules::{Kind, Module, Sink, View, find_loop_body_open, nested_item_end};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::SequentialFloatAccum,
    template: Template::SequentialFloatAccum,
    name: "sequential-float-accum",
    lint: "sequential_float_accum",
    version: 15,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "sequential-float-accum",
        message: "sequential float accumulation serializes IEEE-754 left-to-right addition and \
                  blocks SIMD/GPU tree reductions. Only if reassociation is permitted, consider \
                  `gpu::worklist::reduce_tree` or `bstd::par::reduce` with a fixed grain.",
    }],
};

const SEQUENTIAL_FLOAT_ACCUM: u8 = 0;

/// Maximum simultaneously tracked float accumulators in one unit (bounded, no heap allocation).
const MAX_ACCS: usize = 32;
/// Maximum tracked nested item (`fn`/`impl`/`trait`/`mod`) brace depths.
const MAX_FN_DEPTH: usize = 32;
/// Each identifier updates all live reductions. Bound the number of
/// simultaneous analyses, retaining the outer loops on deeper input.
const MAX_LOOP_DEPTH: usize = 64;

#[derive(Clone, Copy)]
struct FloatAcc<'u> {
    name: &'u str,
    let_idx: usize,
    block_depth: usize,
    fn_depth: usize,
    shadowed_at: Option<usize>,
}

impl<'u> FloatAcc<'u> {
    const EMPTY: FloatAcc<'static> = FloatAcc {
        name: "", let_idx: 0, block_depth: 0, fn_depth: 0, shadowed_at: None,
    };
}

#[derive(Clone, Copy)]
struct Reduction {
    // Keep active loops independent of the source lifetime during mutable traversal.
    name_token: usize,
    invalid: bool,
    hit: Option<usize>,
}

impl Reduction {
    const EMPTY: Self = Self { name_token: 0, invalid: false, hit: None };
}

struct Loop {
    open: usize,
    close: usize,
    skip_to: usize,
    reductions: [Reduction; MAX_ACCS],
    len: usize,
}

pub(crate) struct Stream<'u> {
    accs: [FloatAcc<'u>; MAX_ACCS],
    accs_len: usize,
    fn_depths: [usize; MAX_FN_DEPTH],
    fn_depth: usize,
    block_depth: usize,
    pending_item: bool,
    item_group: u32,
    loops: Vec<Loop>,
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
            loops: Vec::new(),
        }
    }

    pub(crate) fn finish(self, alloc: Alloc<'_>) {
        self.loops.drop_with(alloc);
    }

    fn start_loop(&mut self, view: &View<'u, '_>, sink: &mut Sink<'_, '_>, i: usize) {
        if self.accs_len == 0 || self.loops.len() >= MAX_LOOP_DEPTH {
            return;
        }
        let Some(open) = find_loop_body_open(view, i + 1) else { return };
        let Some(close) = view.closing(open) else { return };
        let mut entry = Loop {
            open, close, skip_to: 0,
            reductions: [Reduction::EMPTY; MAX_ACCS], len: 0,
        };
        for acc in &self.accs[..self.accs_len] {
            if acc.fn_depth == self.fn_depth
                && acc.shadowed_at.is_none()
                && !is_locally_allowed(view, acc.let_idx, "sequential_float_accum")
            {
                // is_zero_float_let has established `let mut <name>`.
                entry.reductions[entry.len] = Reduction { name_token: acc.let_idx + 2, ..Reduction::EMPTY };
                entry.len += 1;
            }
        }
        if entry.len > 0 {
            with alloc = sink.alloc {
                let _recorded = sink.record(self.loops.try_push(entry));
            }
        }
    }

    fn observe_loops(&mut self, view: &View<'u, '_>, sink: &mut Sink<'_, '_>, i: usize) {
        while self.loops.last().is_some_and(|entry| i >= entry.close) {
            let Some(entry) = self.loops.pop() else { break };
            for reduction in &entry.reductions[..entry.len] {
                let Some(hit) = reduction.hit.filter(|_| !reduction.invalid) else { continue };
                if !is_locally_allowed(view, hit, "sequential_float_accum") {
                    // Only a still-active enclosing loop can report this token again.
                    // Retire its matching reduction, keeping the other accumulators live.
                    for parent in self.loops.iter_mut() {
                        for outer in &mut parent.reductions[..parent.len] {
                            outer.invalid |= outer.hit == Some(hit);
                        }
                    }
                    sink.report(view.span(hit, hit + 2), SEQUENTIAL_FLOAT_ACCUM);
                }
            }
        }
        if self.loops.is_empty() {
            return;
        }
        let Some(name) = view.ident(i) else { return };
        let Some(tok) = view.tok(i) else { return };
        if tok.in_comptime() || tok.after_dot() || tok.after_colons() {
            return;
        }
        let nested = nested_item_end(view, i);
        for entry in self.loops.iter_mut() {
            if i >= entry.close {
                continue;
            }
            if i < entry.open {
                // A while condition can read the accumulator, and a for pattern
                // can bind an unrelated variable with the same spelling.
                for reduction in &mut entry.reductions[..entry.len] {
                    reduction.invalid |= view.str_at(reduction.name_token) == name;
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
                if reduction.invalid || tok.is_decl_name() || view.str_at(reduction.name_token) != name {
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
                    // Signature clauses are not the function body.
                    let type_name = i >= 3 && (view.colons(i - 3) || view.pair(i - 3, b'-', b'>'));
                    if i > 0 && super::signature_group(true, view.str_at(i - 1), type_name) {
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
                        if self.accs[a].shadowed_at == Some(self.block_depth) {
                            self.accs[a].shadowed_at = None;
                        }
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
                "let" if !tok.in_comptime() => {
                    if let Some(name) = parse_let_binding_name(view, i) {
                        // A nested binding hides the outer accumulator only until
                        // the end of this block. A same-block rebinding replaces it.
                        let mut a = 0;
                        // Bounded: at most `MAX_ACCS` entries.
                        while a < self.accs_len {
                            let acc = self.accs[a];
                            if acc.fn_depth == self.fn_depth && acc.name == name && acc.shadowed_at.is_none() {
                                if acc.block_depth == self.block_depth {
                                    self.accs[a] = self.accs[self.accs_len - 1];
                                    self.accs_len -= 1;
                                    break;
                                }
                                self.accs[a].shadowed_at = Some(self.block_depth);
                            }
                            a += 1;
                        }
                        if self.accs_len < MAX_ACCS && is_zero_float_let(view, i) {
                            self.accs[self.accs_len] = FloatAcc {
                                name, let_idx: i, block_depth: self.block_depth, fn_depth: self.fn_depth, shadowed_at: None,
                            };
                            self.accs_len += 1;
                        }
                    }
                }
                "for" if is_for_loop_start(view, i) => self.start_loop(view, sink, i),
                "while" if !tok.in_comptime() => self.start_loop(view, sink, i),
                _ => {}
            },
            K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
        }
    }
}


/// Matches `let mut <name> [: <ty>] = <zero_float>;` after parsing the name.
fn is_zero_float_let(view: &View<'_, '_>, let_idx: usize) -> bool {
    if !view.is_ident(let_idx + 1, "mut") {
        return false;
    }
    let Some(eq) = skip_let_type_to_eq(view, let_idx + 3) else { return false };
    is_zero_float_lit(view, eq + 1) && view.punct(eq + 2, b';')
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
    fn comptime_reductions_do_not_mask_runtime_ones() {
        let text = "fn f() { let mut x = 0.0; comptime { for n in ns { x += n; } }
            for n in ns { x += n; } }";
        assert_eq!(found(R, text, FILE), [("sequential-float-accum", "x +=")]);
    }

    #[test]
    fn nested_hits_remain_unique_after_many_sibling_loops() {
        use core::fmt::Write;
        let mut text = blaze_own::FixedString::<4096>::new();
        assert!(text.write_str("fn run() { let mut x = 0.0; ").is_ok());
        for _ in 0..65 {
            assert!(text.write_str("for y in ys { for z in zs { x += z; } } ").is_ok());
        }
        assert!(text.write_str("}").is_ok());
        let alloc = blaze_own::testing::heap().alloc();
        let mut out = Findings::new_in(alloc);
        let unit = Unit { text: text.as_str(), holes: &[], scope: FILE };
        assert!(lint(&RuleSet::only(&[R]), &unit, alloc, &mut out).is_ok());
        assert_eq!(out.list.len(), 65);
        assert!(out.list.iter().zip(out.list.iter().skip(1)).all(|(a, b)| a.range.start < b.range.start));
    }

    #[test]
    fn repeated_nested_loops_keep_the_outer_reduction_and_dyn_binding() {
        use core::fmt::Write;
        let mut text = blaze_own::FixedString::<16384>::new();
        assert!(text.write_str("fn run(fs: &[&dyn Fn(u32)]) { let mut x = 0.0; ").is_ok());
        for _ in 0..512 {
            assert!(text.write_str("for f in fs { ").is_ok());
        }
        assert!(text.write_str("x += 1.0; n |> f;").is_ok());
        for _ in 0..512 {
            assert!(text.write_str("}").is_ok());
        }
        assert!(text.write_str("}").is_ok());
        assert_eq!(found(R, text.as_str(), FILE), [("sequential-float-accum", "x +=")]);
        assert_eq!(found(Rule::DynDispatchInHotLoop, text.as_str(), FILE), [("dyn-in-loop", "f")]);
    }

    #[test]
    fn flags_sequential_float_accumulators() {
        assert_eq!(
            found(R, "fn f() { let mut x = 0.0; { let mut x = 0; for n in ns { x+=n; } } for y in ys { x += y; } }", FILE),
            [("sequential-float-accum", "x +=")]
        );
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
        assert!(msg.as_str().contains("reassociation is permitted"), "msg: {}", msg.as_str());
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
                "fn f() { let mut x = 0.0; for mut x in xs { x += 1; } }",
                "fn scoped(xs: &[f32]) { { let mut acc = 0.0; } let mut acc = 1; for &x in xs { acc += 1; } }",
                // Nested `fn` inside a function does not inherit outer `acc`.
                "fn outer(xs: &[f32]) { let mut acc = 0.0; fn inner(xs: &[u32]) { let mut acc = 0; for &x in xs { acc += x; } } inner(&[]); }",
                // Comptime `for const` is unrolled.
                "fn unroll() { let mut acc = 0.0; for const f in fields_of::<T>() { acc += 1.0; } }",
                "fn unroll(x: T) { let mut acc = 0.0; inline for (name, value) in x { acc += value; } }",
                "fn unroll() { let mut acc = 0.0; comptime for f in FIELDS { acc += 1.0; } }",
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
