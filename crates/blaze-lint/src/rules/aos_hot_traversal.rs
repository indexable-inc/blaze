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

use crate::rules::scope_track::is_locally_allowed;
use crate::rules::{Kind, Module, Sink, View, find_loop_body_open, nested_item_end};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::AosHotTraversal,
    template: Template::AosHotTraversal,
    name: "aos-hot-traversal",
    lint: "aos_hot_traversal",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "aos-hot-traversal",
        message: "loop accesses only 1 field of each struct element (Array-of-Structs traversal \
                  wastes cache lines and breaks GPU coalesced loads): consider `bstd::soa` / \
                  `bstd::rows` columnar storage (`#[allow(blaze::aos_hot_traversal)]` to silence)",
    }],
    check,
};

const AOS_HOT_TRAVERSAL: u8 = 0;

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

pub(crate) fn check(view: &View<'_>, sink: &mut Sink<'_, '_>) {
    let len = view.len();
    let mut i = 0usize;
    // Bounded: advances `i` by 1 each iteration up to `len`.
    while i < len {
        if let Some(tok) = view.tok(i)
            && !tok.in_attr()
            && !tok.after_dot()
            && !tok.after_colons()
            && !tok.in_impl_hdr()
            && view.is_ident(i, "for")
            && let Some((item_name, body_open, body_close)) = match_slice_for_loop(view, i)
            && is_single_field_traversal(view, body_open + 1, body_close, item_name)
            && !is_locally_allowed(view, i, "aos_hot_traversal")
        {
            sink.report(view.span(i, body_open - 1), AOS_HOT_TRAVERSAL);
        }
        i += 1;
    }
}

/// Matches `for <item> in &<slice> { ... }` or `for <item> in <slice>.iter() { ... }`
/// (including `&mut`, `&uniq`, `.iter_mut()`).
fn match_slice_for_loop<'u>(view: &View<'u>, for_at: usize) -> Option<(&'u str, usize, usize)> {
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
fn is_slice_iter_expr(view: &View<'_>, from: usize, to: usize) -> bool {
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

/// Returns true when `body_from..body_to` accesses `item_name` at least once, ONLY through 1
/// distinct named `.field` (never as a whole struct, deref, method call, or tuple index), and is
/// not a trivial 1-statement debug/print loop.
fn is_single_field_traversal(view: &View<'_>, from: usize, to: usize, item_name: &str) -> bool {
    let mut only_field: Option<&str> = None;
    let mut field_reads = 0usize;
    let mut saw_debug_print = false;
    let mut top_semis = 0usize;
    let mut brace_depth = 0u32;

    let mut k = from;
    // Bounded: `k` strictly increases up to `to`.
    while k < to {
        if let Some(end) = nested_item_end(view, k) {
            k = (end + 1).min(to);
            continue;
        }
        let Some(tok) = view.tok(k) else { break };
        if tok.in_attr() {
            k += 1;
            continue;
        }
        if view.punct(k, b'{') {
            brace_depth = brace_depth.saturating_add(1);
        } else if view.punct(k, b'}') {
            brace_depth = brace_depth.saturating_sub(1);
        } else if brace_depth == 0 && view.punct(k, b';') {
            top_semis += 1;
        }

        // Detect debug/print/log macros (`println!`, `dbg!`, `info!`, ...).
        if !tok.after_dot()
            && k + 1 < to
            && view.punct(k + 1, b'!')
            && let Some(mac) = view.ident(k)
            && DEBUG_PRINT_MACROS.contains(&mac)
        {
            saw_debug_print = true;
        }

        if !tok.after_dot()
            && !tok.after_colons()
            && !tok.is_decl_name()
            && view.is_ident(k, item_name)
        {
            // Shadowing (`let item = ...`) or deref (`*item`) or address-of (`&item` without field).
            if k > from && matches!(view.ident(k - 1), Some("let" | "mut")) {
                return false;
            }
            // Must be immediately followed by `. <field>` (not `..`, not `.0`, not `.method(`).
            if k + 2 >= to || !view.punct(k + 1, b'.') || view.pair(k + 1, b'.', b'.') {
                return false;
            }
            let Some(field) = view.ident(k + 2) else {
                // Tuple index (`item.0`) or malformed access: skip.
                return false;
            };
            // Method call (`item.foo(...)` or `item.foo::<...>(...)`) may touch arbitrary fields.
            if k + 3 < to && (view.punct(k + 3, b'(') || view.colons(k + 3)) {
                return false;
            }
            match only_field {
                None => only_field = Some(field),
                Some(prev) if prev != field => return false,
                Some(_) => {}
            }
            field_reads += 1;
            k += 3;
            continue;
        }
        k += 1;
    }

    if field_reads == 0 || only_field.is_none() {
        return false;
    }
    // Skip trivial 1-statement debug/print/logging loops.
    if saw_debug_print && top_semis <= 1 {
        return false;
    }
    true
}

#[cfg(test)]
mod tests {
    use blaze_own::String as OwnString;

    use crate::rules::tests::{FILE, found, none};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint, show_message};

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
        let mut msg = OwnString::new_in(alloc);
        show_message(&only, src, &out, &out.list[0], &mut msg);
        assert!(msg.as_str().contains("bstd::soa"), "msg: {}", msg.as_str());
        assert!(msg.as_str().contains("bstd::rows"), "msg: {}", msg.as_str());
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
