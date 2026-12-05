#![blaze::spelling_table = "alloc and clock parameter spellings checked by manual-cap-threading"]
//! `manual-cap-threading` (`blaze::manual_cap_threading`, deny-by-default): denies threading
//! `alloc: &A` / `clock: &C` capability parameters manually through `#![blaze::sans_io]`
//! functions when Blaze `using (alloc: &A, clock: &C)` lexical capabilities apply.
//!
//! Strictly item-local (`whole == split`), `#![no_std]`, `#![forbid(unsafe_code)]`, zero `as` casts.

use crate::engine::K;
use crate::rules::scope_track::{is_locally_allowed, matching_angle_close};
use crate::rules::{Kind, Module, Sink, View};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::ManualCapThreading,
    template: Template::ManualCapThreading,
    name: "manual-cap-threading",
    lint: "manual_cap_threading",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "manual-cap-threading",
        message: "manually threading `alloc`/`clock` capability parameter through a \
                  `#![blaze::sans_io]` function: move it into a Blaze `using (alloc: &A)` / \
                  `using (clock: &C)` capability clause instead",
    }],
    check,
};

const MANUAL_CAP_THREADING: u8 = 0;

pub(crate) fn check(view: &View<'_>, sink: &mut Sink<'_, '_>) {
    if !view.scope.sans_io {
        return;
    }
    let len = view.len();
    let mut i = 0usize;
    // Bounded: advances `i` strictly up to `len`.
    while i < len {
        if let Some(tok) = view.tok(i)
            && !tok.in_attr()
            && !tok.after_dot()
            && !tok.after_colons()
            && view.is_ident(i, "fn")
            && view.ident(i + 1).is_some()
            && !is_locally_allowed(view, i, "manual_cap_threading")
        {
            check_fn_sig_params(view, sink, i);
        }
        i += 1;
    }
}

fn check_fn_sig_params(view: &View<'_>, sink: &mut Sink<'_, '_>, fn_idx: usize) {
    let mut cur = fn_idx + 2;
    if view.punct(cur, b'<') {
        let Some(close_ang) = matching_angle_close(view, cur) else { return };
        cur = close_ang + 1;
    }
    if !view.punct(cur, b'(') {
        return;
    }
    let Some(params_close) = view.closing(cur) else { return };
    // Scan each top-level parameter inside `( ... )`.
    let mut p = cur + 1;
    while p < params_close {
        // Skip outer attributes on parameter.
        while p < params_close && view.punct(p, b'#') && view.punct(p + 1, b'[') {
            let Some(close) = view.closing(p + 1) else { return };
            p = close + 1;
        }
        if p >= params_close {
            break;
        }
        let param_start = p;
        // Find top-level comma or end of param list.
        let param_end = find_param_end(view, p, params_close);
        check_one_param(view, sink, param_start, param_end);
        p = if param_end < params_close && view.punct(param_end, b',') {
            param_end + 1
        } else {
            param_end
        };
    }
}

fn find_param_end(view: &View<'_>, from: usize, to: usize) -> usize {
    let mut cur = from;
    let mut group = 0u32;
    let mut angles = 0u32;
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
                return cur;
            }
        }
        cur += 1;
    }
    to
}

/// Checks if a single parameter slice is `alloc: &[mut|uniq] <A|Alloc|BrandedAlloc...>` or
/// `clock: &[mut|uniq] <C|Clock...>`.
fn check_one_param(view: &View<'_>, sink: &mut Sink<'_, '_>, from: usize, to: usize) {
    let mut cur = from;
    while cur < to && matches!(view.ident(cur), Some("mut" | "ref")) {
        cur += 1;
    }
    let Some(param_name) = view.ident(cur) else { return };
    let is_alloc = param_name == "alloc";
    let is_clock = param_name == "clock";
    if !is_alloc && !is_clock {
        return;
    }
    if !(cur + 2 < to && view.punct(cur + 1, b':') && !view.colons(cur + 1)) {
        return;
    }
    let mut ty_idx = cur + 2;
    if !view.punct(ty_idx, b'&') {
        return;
    }
    ty_idx += 1;
    // Skip optional lifetime `'a`.
    if ty_idx < to && view.kind(ty_idx) == Some(K::Life) {
        ty_idx += 1;
    }
    // Skip optional `mut` / `uniq`.
    if ty_idx < to && matches!(view.ident(ty_idx), Some("mut" | "uniq")) {
        ty_idx += 1;
    }
    // Skip optional `dyn` / `impl`.
    if ty_idx < to && matches!(view.ident(ty_idx), Some("dyn" | "impl")) {
        ty_idx += 1;
    }
    // Walk path segments (`bstd::clock::Clock` -> last ident `Clock`).
    let mut last_ident = view.ident(ty_idx);
    while ty_idx + 2 < to && view.colons(ty_idx + 1) {
        ty_idx += 3;
        last_ident = view.ident(ty_idx);
    }
    let Some(ty_ident) = last_ident else { return };
    let matches_cap = (is_alloc
        && matches!(ty_ident, "A" | "Alloc" | "Allocator" | "BrandedAlloc" | "Frame" | "Heap"))
        || (is_clock && matches!(ty_ident, "C" | "Clock" | "SimClock"));
    if matches_cap && to > from {
        sink.report(view.span(from, to - 1), MANUAL_CAP_THREADING);
    }
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, found};
    use crate::{Level, RootMarks, Rule, Scope, Step, Template, TestBits};

    const R: Rule = Rule::ManualCapThreading;

    fn sans_io_scope() -> Scope {
        RootMarks::read("#![blaze::sans_io]\n").scope(Scope::file(TestBits::NONE, false, false))
    }

    #[test]
    fn registration_is_deny_by_default() {
        assert!(R.name() == "manual-cap-threading");
        assert!(R.lint() == Some("manual_cap_threading"));
        assert!(Template::ManualCapThreading.rule() == R);
        for step in [Step::Rust, Step::Suggest, Step::Edition, Step::Strict] {
            assert!(step.levels().of(R) == Level::Error);
        }
    }

    #[test]
    fn denies_manual_alloc_and_clock_threading_in_sans_io() {
        let sio = sans_io_scope();
        assert!(
            found(R, "fn parse<A>(bytes: &[u8], alloc: &A) -> u32 { 0 }", sio)
                == [("manual-cap-threading", "alloc: &A")]
        );
        assert!(
            found(R, "fn step<C>(x: u32, clock: &C) -> u64 { 0 }", sio)
                == [("manual-cap-threading", "clock: &C")]
        );
        assert!(
            found(R, "fn run<A, C>(alloc: &A, clock: &C) {}", sio)
                == [
                    ("manual-cap-threading", "alloc: &A"),
                    ("manual-cap-threading", "clock: &C"),
                ]
        );

        // Using clause, non-sans-IO crate, and explicit allow are clean.
        assert!(found(R, "fn parse<A>(bytes: &[u8]) using (alloc: &A) -> u32 { 0 }", sio).is_empty());
        assert!(found(R, "fn parse<A>(bytes: &[u8], alloc: &A) -> u32 { 0 }", FILE).is_empty());
        assert!(
            found(
                R,
                "#[allow(blaze::manual_cap_threading)]\nfn parse<A>(alloc: &A) {}",
                sio,
            )
            .is_empty()
        );
    }
}
