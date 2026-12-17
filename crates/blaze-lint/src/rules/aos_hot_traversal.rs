#![blaze::spelling_table = "iterator and debug macro spellings checked by the token-level aos-hot-traversal lint"]
//! `aos-hot-traversal` (`blaze::aos_hot_traversal`): warns on `for <item> in <slice>.iter()` /
//! `for <item> in &<slice>` loops that access only 1 distinct named `.field` on `<item>` with no
//! whole-struct pass (`fn(item)`, `*item`, method calls), suggesting `bstd::soa` / `bstd::rows`
//! columnar storage for CPU cache-line density and GPU coalesced loads.
//!
//! Carefully skips:
//! - loops accessing 2 or more distinct fields (`item.pos` + `item.vel`),
//! - loops passing `<item>` as a whole struct (`draw(item)`, `*item`, `item.method()`),
//! - tuple element accesses (`pair.0`) and destructured patterns (`for (a, b) in ...`),
//! - trivial 1-statement debug/print/log loops (`println!("{}", item.name);`),
//! - `for<'a>`, `for const`, `impl Trait for Type`, and nested items (`whole == split`),
//! - test code (`TestBits::ANY`) and `#[allow(blaze::aos_hot_traversal)]` /
//!   `#[expect(blaze::aos_hot_traversal)]` / `#![allow(blaze::aos_hot_traversal)]`.

use blaze_own::{Alloc, DropWith, cap::Vec};

use crate::rules::scope_track::is_locally_allowed;
use crate::rules::{Kind, Module, Sink, View, find_loop_body_open, nested_item_end};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::AosHotTraversal,
    template: Template::AosHotTraversal,
    name: "aos-hot-traversal",
    lint: "aos_hot_traversal",
    version: 13,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "aos-hot-traversal",
        message: "loop accesses only 1 field of each struct element (Array-of-Structs traversal \
                  wastes cache lines and breaks GPU coalesced loads): consider `bstd::soa` / \
                  `bstd::rows` columnar storage",
    }],
};

const AOS_HOT_TRAVERSAL: u8 = 0;
// Each open loop observes body tokens. Bound the concurrent observers,
// retaining full coverage of the outer traversals on pathological nesting.
const MAX_ACTIVE_TRAVERSALS: usize = 64;

const DEBUG_PRINT_MACROS: [&str; 10] = [
    "println",
    "print",
    "eprintln",
    "eprint",
    "dbg",
    "trace",
    "debug",
    "info",
    "warn",
    "error",
];

struct Traversal<'u> {
    at: usize,
    open: usize,
    close: usize,
    next: usize,
    name: &'u str,
    field: Option<&'u str>,
    invalid: bool,
    saw_debug_print: bool,
    top_semis: usize,
    brace_depth: u32,
}

pub(crate) struct Stream<'u> {
    loops: Vec<Traversal<'u>>,
}

impl<'u> Stream<'u> {
    pub(crate) fn new() -> Self {
        Self { loops: Vec::new() }
    }

    pub(crate) fn finish(self, alloc: Alloc<'_>) {
        self.loops.drop_with(alloc);
    }

    pub(crate) fn token(&mut self, view: &View<'u, '_>, sink: &mut Sink<'_, '_>, i: usize) {
        while self.loops.last().is_some_and(|entry| i >= entry.close) {
            let Some(entry) = self.loops.pop() else { break };
            if !entry.invalid && entry.field.is_some()
                && !(entry.saw_debug_print && entry.top_semis <= 1)
            {
                sink.report(view.span(entry.at, entry.open - 1), AOS_HOT_TRAVERSAL);
            }
        }
        let Some(tok) = view.tok(i) else { return };
        let nested = if self.loops.is_empty() { None } else { nested_item_end(view, i) };
        if !tok.in_attr() && !tok.in_comptime() {
            for entry in self.loops.iter_mut() {
                if entry.invalid || i < entry.next || i >= entry.close {
                    continue;
                }
                if let Some(end) = nested {
                    entry.next = end + 1;
                    continue;
                }
                entry.observe(view, i);
            }
            if self.loops.len() < MAX_ACTIVE_TRAVERSALS && super::func_scan::is_for_loop_start(view, i) {
                let Some((name, open, close)) = match_slice_for_loop(view, i) else { return };
                if is_locally_allowed(view, i, "aos_hot_traversal") {
                    return;
                }
                with alloc = sink.alloc {
                    let traversal = Traversal {
                        at: i, open, close, next: open + 1, name,
                        field: None, invalid: false, saw_debug_print: false,
                        top_semis: 0, brace_depth: 0,
                    };
                    let _recorded = sink.record(self.loops.try_push(traversal));
                }
            }
        }
    }
}

impl<'u> Traversal<'u> {
    fn observe(&mut self, view: &View<'u, '_>, i: usize) {
        let Some(tok) = view.tok(i) else { return };
        if view.punct(i, b'{') {
            self.brace_depth = self.brace_depth.saturating_add(1);
        } else if view.punct(i, b'}') {
            self.brace_depth = self.brace_depth.saturating_sub(1);
        } else if self.brace_depth == 0 && view.punct(i, b';') {
            self.top_semis += 1;
        }
        if !tok.after_dot() && i + 1 < self.close && view.punct(i + 1, b'!')
            && view.ident(i).is_some_and(|mac| DEBUG_PRINT_MACROS.contains(&mac))
        {
            self.saw_debug_print = true;
        }
        if tok.after_dot() || tok.after_colons() || tok.is_decl_name() || !view.is_ident(i, self.name) {
            return;
        }
        if (i > self.open + 1 && matches!(view.ident(i - 1), Some("let" | "mut")))
            || i + 2 >= self.close || !view.punct(i + 1, b'.') || view.pair(i + 1, b'.', b'.')
            || matches!(view.ident(i + 2), Some("match" | "await"))
            || (i + 3 < self.close && (view.punct(i + 3, b'(') || view.colons(i + 3)))
        {
            self.invalid = true;
            return;
        }
        let Some(field) = view.ident(i + 2) else {
            self.invalid = true;
            return;
        };
        if self.field.is_some_and(|previous| previous != field) {
            self.invalid = true;
        } else {
            self.field = Some(field);
            self.next = i + 3;
        }
    }
}

/// Matches `for <item> in &<slice> { ... }` or `for <item> in <slice>.iter() { ... }`
/// (including `&mut`, `&uniq`, `.iter_mut()`).
fn match_slice_for_loop<'u>(view: &View<'u, '_>, for_at: usize) -> Option<(&'u str, usize, usize)> {
    let item_name = view.ident(for_at + 1)?;
    if matches!(item_name, "const" | "mut" | "_") {
        return None;
    }
    if !view.is_ident(for_at + 2, "in") {
        return None;
    }
    let iter_start = for_at + 3;
    let body_open = find_loop_body_open(view, iter_start)?;
    let body_close = view.closing(body_open)?;
    if body_open <= iter_start {
        return None;
    }
    let iter_end = body_open - 1;
    if !is_slice_iter_expr(view, iter_start, iter_end) {
        return None;
    }
    Some((item_name, body_open, body_close))
}

/// True when `from..=to` is `&<expr>` / `&mut <expr>` / `&uniq <expr>` or `<expr>.iter()` /
/// `<expr>.iter_mut()`, with no top-level range `..`.
fn is_slice_iter_expr(view: &View<'_, '_>, from: usize, to: usize) -> bool {
    if from > to {
        return false;
    }
    // Reject range expressions (`0..n`, `a..=b`) at depth 0.
    let mut k = from;
    let mut group = 0u32;
    // Bounded: scans `from..=to`.
    while k <= to {
        if view.punct(k, b'(') || view.punct(k, b'[') {
            group = group.saturating_add(1);
        } else if view.punct(k, b')') || view.punct(k, b']') {
            group = group.saturating_sub(1);
        } else if group == 0 && view.pair(k, b'.', b'.') {
            return false;
        }
        k += 1;
    }

    // Form 1: `&<slice>` / `&mut <slice>` / `&uniq <slice>`
    if view.punct(from, b'&') {
        return to > from;
    }
    // Form 2: `<slice>.iter()` / `<slice>.iter_mut()`
    if to >= from + 3
        && view.punct(to, b')')
        && view.punct(to - 1, b'(')
        && matches!(view.ident(to - 2), Some("iter" | "iter_mut"))
        && view.punct(to - 3, b'.')
        && !view.pair(to - 3, b'.', b'.')
    {
        return true;
    }
    false
}


#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, found, message, none};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint};

    const R: Rule = Rule::AosHotTraversal;

    #[test]
    fn registration_metadata() {
        assert!(R.name() == "aos-hot-traversal");
        assert!(Rule::from_name("aos-hot-traversal") == Some(R));
        assert!(R.lint() == Some("aos_hot_traversal"));
        assert!(Rule::from_lint("aos_hot_traversal") == Some(R));
        assert!(Template::AosHotTraversal.rule() == R);
        assert!(!R.typed());
        assert!(crate::pgo::is_perf_rule(R));

        let allow = RootMarks::read("#![allow(blaze::aos_hot_traversal)]\nfn f() {}");
        assert!(allow.levels(Step::Suggest.levels()).of(R) == Level::Off);
        let deny = RootMarks::read("#![deny(blaze::aos_hot_traversal)]\nfn f() {}");
        assert!(deny.rules(Step::Rust.rules()).runs(R));
        assert!(deny.levels(Step::Rust.levels()).of(R) == Level::Error);
    }

    #[test]
    fn flags_single_field_aos_traversals() {
        assert!(
            found(R, "fn total_mass(ps: &[Particle]) -> f32 { let mut m = 0.0; for p in ps.iter() { m += p.mass; } m }", FILE)
                == [("aos-hot-traversal", "for p in ps.iter()")]
        );
        assert!(
            found(R, "fn sum_x(ps: &[Particle]) -> f32 { let mut s = 0.0; for p in &ps { s += p.pos.x + p.pos.y; } s }", FILE)
                == [("aos-hot-traversal", "for p in &ps")]
        );
        assert!(
            found(R, "fn scale(ps: &mut [Particle]) { for p in ps.iter_mut() { p.weight *= 2.0; } }", FILE)
                == [("aos-hot-traversal", "for p in ps.iter_mut()")]
        );

        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn f(ps: &[Particle]) { for p in ps.iter() { use_val(p.weight); } }";
        let only = RuleSet::only(&[R]);
        let mut out = Findings::new_in(alloc);
        assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
        assert!(out.list.len() == 1);
        let msg = message(&only, src, &out, &out.list[0]);
        assert!(msg.as_str().contains("bstd::soa"), "msg: {}", msg.as_str());
        assert!(msg.as_str().contains("bstd::rows"), "msg: {}", msg.as_str());
    }

    #[test]
    fn postfix_match_uses_the_receiver_and_comptime_is_not_a_hot_traversal() {
        let scope = FILE.in_blaze_edition();
        for src in [
            "fn f() { for p in &ps { p.match { A => x, B => y }; } }",
            "fn f() { comptime { for p in &ps { use_val(p.mass); } } }",
            "comptime fn f() -> type { for p in &ps { use_val(p.mass); } T }",
        ] {
            assert!(found(R, src, scope).is_empty());
        }
        let src = "fn f() { for p in &ps { p.kind.match { A => x, B => y }; } }";
        assert_eq!(found(R, src, scope), [("aos-hot-traversal", "for p in &ps")]);
    }

    #[test]
    fn skips_multi_field_whole_struct_methods_prints_allows_and_tests() {
        none(
            R,
            &[
                // Multiple distinct fields accessed: AoS is well-utilized.
                "fn step(ps: &mut [Particle]) { for p in ps.iter_mut() { p.pos += p.vel; } }",
                // Whole-struct pass to function.
                "fn render(ps: &[Particle]) { for p in ps.iter() { draw(p); } }",
                // Deref of whole struct.
                "fn copy_all(ps: &[Particle], out: &mut Vec<Particle>) { for p in &ps { out.push(*p); } }",
                // Method call on struct element.
                "fn tick(ps: &mut [Particle]) { for p in ps.iter_mut() { p.integrate(); } }",
                // Tuple element access (`.0`) is not a named struct field.
                "fn sum_keys(pairs: &[(u32, u32)]) -> u32 { let mut s = 0; for pair in pairs.iter() { s += pair.0; } s }",
                // Trivial 1-line debug/print loop.
                "fn dump(ps: &[Particle]) { for p in ps.iter() { println!(\"{}\", p.name); } }",
                "fn dump2(ps: &[Particle]) { for p in &ps { dbg!(p.id); } }",
                "fn unroll() { inline for f in &FIELDS { use_f(f.name); } }",
                // Comptime `for const` loop.
                "fn unroll() { for const f in &FIELDS { use_f(f.name); } }",
                // Local allows.
                "#[allow(blaze::aos_hot_traversal)]\nfn f(ps: &[Particle]) { for p in ps.iter() { use_val(p.weight); } }",
                "fn f(ps: &[Particle]) { #[expect(blaze::aos_hot_traversal, reason = \"cold\")] for p in &ps { use_val(p.weight); } }",
                "#![allow(blaze::aos_hot_traversal)]\nfn f(ps: &[Particle]) { for p in ps.iter() { use_val(p.weight); } }",
                // Test code is exempt.
                "#[test]\nfn t() { for p in ps.iter() { use_val(p.weight); } }",
                "#[cfg(test)]\nmod tests { fn h(ps: &[Particle]) { for p in &ps { use_val(p.weight); } } }",
            ],
        );

        assert!(
            found(
                R,
                "fn f(ps: &[Particle]) { for p in ps.iter() { use_val(p.weight); } }",
                Scope::file(TestBits::CFG, false, false),
            )
            .is_empty()
        );
    }
}
