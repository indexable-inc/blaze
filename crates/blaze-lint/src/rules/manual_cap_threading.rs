#![blaze::spelling_table = "alloc and clock parameter spellings checked by manual-cap-threading"]
//! `manual-cap-threading` (`blaze::manual_cap_threading`, deny-by-default): denies threading
//! `alloc: &A` / `clock: &C` capability parameters manually through `#![blaze::sans_io]`
//! functions when Blaze `using (alloc: Alloc<'_>, clock: Clock)` lexical capabilities apply.
//!
//! Strictly item-local (`whole == split`), `#![no_std]`, `#![forbid(unsafe_code)]`, zero `as` casts.

use blaze_own::{Alloc, DropWith, cap::Vec};

use crate::engine::K;
use crate::rules::scope_track::{is_locally_allowed, matching_angle_close};
use crate::rules::{Kind, Module, Sink, View};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::ManualCapThreading,
    template: Template::ManualCapThreading,
    name: "manual-cap-threading",
    lint: "manual_cap_threading",
    version: 2,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "manual-cap-threading",
        message: "manually threading `alloc`/`clock` capability parameter through a \
                  `#![blaze::sans_io]` function: move it into a Blaze `using alloc: Alloc<'_>` / \
                  `using clock: Clock` capability clause instead",
    }],
};

const MANUAL_CAP_THREADING: u8 = 0;

pub(crate) struct Stream {
    signatures: Vec<Params>,
}

struct Params {
    start: usize,
    close: usize,
    skip_until: usize,
    angles: u32,
}

impl Stream {
    pub(crate) fn new() -> Self {
        Self { signatures: Vec::new() }
    }

    pub(crate) fn finish(self, alloc: Alloc<'_>) {
        self.signatures.drop_with(alloc);
    }

    pub(crate) fn token(&mut self, view: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize) {
        if !view.scope.sans_io {
            return;
        }
        // A function declared inside a parameter's delimited group lies wholly
        // inside its parent's skip range. Only the innermost frame can advance.
        if let Some(params) = self.signatures.last_mut()
            .filter(|params| i >= params.start && i >= params.skip_until && i <= params.close)
        {
            if i == params.close || (view.punct(i, b',') && params.angles == 0) {
                if params.start < i {
                    check_one_param(view, sink, params.start, i);
                }
                params.start = i + 1;
            } else if i == params.start && view.punct(i, b'#') && view.punct(i + 1, b'[') {
                params.start = view.closing(i + 1).map_or(params.close + 1, |close| close + 1);
            } else if let Some(close) = view.closing(i) {
                params.skip_until = close + 1;
            } else if view.punct(i, b'<') {
                params.angles = params.angles.saturating_add(1);
            } else if view.punct(i, b'>') && !view.after_pipe(i + 1) && !(i > 0 && view.pair(i - 1, b'-', b'>')) {
                params.angles = params.angles.saturating_sub(1);
            }
        }
        while self.signatures.last().is_some_and(|params| params.close <= i) {
            self.signatures.pop();
        }
        if view.is_ident(i, "fn")
            && view.tok(i).is_some_and(|tok| !tok.in_attr() && !tok.after_dot() && !tok.after_colons())
            && view.path_ident(i + 1).is_some()
            && !is_locally_allowed(view, i, "manual_cap_threading")
        {
            let Some(open) = params_open(view, i) else { return };
            let Some(close) = view.closing(open) else { return };
            with alloc = sink.alloc {
                self.signatures.push(Params { start: open + 1, close, skip_until: 0, angles: 0 });
            }
        }
    }
}

fn params_open(view: &View<'_, '_>, fn_idx: usize) -> Option<usize> {
    let mut cur = fn_idx + 2;
    if view.punct(cur, b'<') {
        cur = matching_angle_close(view, cur)? + 1;
    }
    view.punct(cur, b'(').then_some(cur)
}

/// Checks if a single parameter slice is `alloc: &[mut|uniq] <A|Alloc|BrandedAlloc...>` or
/// `clock: &[mut|uniq] <C|Clock...>`.
fn check_one_param(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, from: usize, to: usize) {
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
    fn nested_signatures_restore_the_outer_parameter_cursor() {
        use core::fmt::Write;

        let mut text = blaze_own::FixedString::<32768>::new();
        for _ in 0..512 {
            assert!(text.write_str("fn f(x: [u8; { ").is_ok());
        }
        assert!(text.write_str("fn inner(clock: &C) {}").is_ok());
        for _ in 0..512 {
            assert!(text.write_str(" 1 }]) {}").is_ok());
        }
        assert_eq!(found(R, &text, sans_io_scope()), [("manual-cap-threading", "clock: &C")]);
    }

    #[test]
    fn denies_manual_alloc_and_clock_threading_in_sans_io() {
        let sio = sans_io_scope();
        assert_eq!(
            found(R, "#[blaze::reflect] pub comptime fn r#type(alloc: &A) -> type using { clock: Clock } { T }", sio),
            [("manual-cap-threading", "alloc: &A")]
        );
        assert_eq!(
            found(R, "fn outer(x: [u8; { fn inner(clock: &C) {} 4 }], alloc: &A) {}", sio),
            [("manual-cap-threading", "clock: &C"), ("manual-cap-threading", "alloc: &A")]
        );
        assert!(found(R, "comptime fn build(cb: fn(&A)) -> type using { alloc: &A } { T }", sio).is_empty());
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

        assert!(super::RULE.kinds[0].message.contains("using alloc: Alloc<'_>"));
        assert!(found(R, "fn run() using (alloc: Alloc<'_>, clock: Clock) {}", sio).is_empty());
        // Using clause, non-sans-IO crate, and explicit allow are clean.
        assert!(found(R, "fn parse(bytes: &[u8]) -> u32 using alloc: Alloc<'_> { 0 }", sio).is_empty());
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
