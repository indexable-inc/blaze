#![blaze::spelling_table = "dyn keyword and GPU shader attribute spellings checked by the token-level dyn-dispatch-in-hot-loop lint"]
//! `dyn-dispatch-in-hot-loop` (`blaze::dyn_dispatch_in_hot_loop`): warns on `dyn` trait-object
//! casts, parameters, or locals (`&dyn ...`, `&mut dyn ...`, `&uniq dyn ...`, `Box<dyn ...>`)
//! used or called inside a `for`/`while`/`loop` body, or anywhere inside `#[gpu::kernel]` /
//! `#[gpu::fragment]` / `#[gpu::vertex]`.
//!
//! Explains that indirect vtable dispatch defeats inlining, SIMD vectorization, and GPU execution,
//! suggesting an `enum` + `VariantPatTy`, generic `<F: Fn(...)>`, or `for const` comptime dispatch.
//!
//! Exempt in test code (`TestBits::ANY`) and locally suppressible with
//! `#[allow(blaze::dyn_dispatch_in_hot_loop)]` / `#[expect(blaze::dyn_dispatch_in_hot_loop)]` /
//! `#![allow(blaze::dyn_dispatch_in_hot_loop)]`.

use crate::engine::K;
use crate::rules::scope_track::is_locally_allowed;
use crate::rules::{Kind, Module, Sink, View, find_fn_parts, find_loop_body_open, fn_has_gpu_attr, nested_item_end};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::DynDispatchInHotLoop,
    template: Template::DynDispatchInHotLoop,
    name: "dyn-dispatch-in-hot-loop",
    lint: "dyn_dispatch_in_hot_loop",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[
        Kind {
            name: "dyn-in-loop",
            message: "dynamic dispatch (`dyn` trait object) inside a loop defeats inlining and \
                      SIMD vectorization: use an `enum` with `VariantPatTy`, a generic \
                      `<F: Fn(...)>`, or `for const` comptime dispatch \
                      (`#[allow(blaze::dyn_dispatch_in_hot_loop)]` to silence)",
        },
        Kind {
            name: "dyn-in-gpu-shader",
            message: "dynamic dispatch (`dyn` trait object) cannot execute on GPU and defeats \
                      inlining: use an `enum` with `VariantPatTy`, a generic `<F: Fn(...)>`, or \
                      `for const` comptime dispatch (`#[allow(blaze::dyn_dispatch_in_hot_loop)]` \
                      to silence)",
        },
    ],
    check,
};

const DYN_IN_LOOP: u8 = 0;
const DYN_IN_GPU_SHADER: u8 = 1;

const MAX_DYN_VARS: usize = 16;
const MAX_REPORTED: usize = 64;

struct Reported {
    idxs: [usize; MAX_REPORTED],
    len: usize,
}

impl Reported {
    const fn new() -> Reported {
        Reported { idxs: [0; MAX_REPORTED], len: 0 }
    }

    fn record(&mut self, idx: usize) -> bool {
        let mut k = 0;
        // Bounded: at most `MAX_REPORTED` entries.
        while k < self.len {
            if self.idxs[k] == idx {
                return false;
            }
            k += 1;
        }
        if self.len < MAX_REPORTED {
            self.idxs[self.len] = idx;
            self.len += 1;
        }
        true
    }
}

pub(crate) fn check(view: &View<'_>, sink: &mut Sink<'_, '_>) {
    let len = view.len();
    let mut reported = Reported::new();
    let mut i = 0usize;
    // Bounded: advances `i` by 1 each iteration up to `len`.
    while i < len {
        if let Some(tok) = view.tok(i)
            && !tok.in_attr()
        {
            if !tok.after_dot()
                && !tok.after_colons()
                && view.is_ident(i, "fn")
                && let Some((params_open, params_close, body_open, body_close)) = find_fn_parts(view, i)
            {
                let is_gpu = fn_has_gpu_attr(view, i, &["kernel", "fragment", "vertex"]);
                if is_gpu {
                    check_gpu_fn(view, sink, params_open + 1, body_open, body_close, &mut reported);
                } else {
                    check_cpu_fn(view, sink, params_open + 1, params_close, body_open + 1, body_close, &mut reported);
                }
            } else if tok.in_loop() && is_dyn_keyword(view, i) {
                if !is_locally_allowed(view, i, "dyn_dispatch_in_hot_loop") && reported.record(i) {
                    sink.report(view.span(i, i + 1), DYN_IN_LOOP);
                }
            }
        }
        i += 1;
    }
}

/// Checks a `#[gpu::kernel]` / `#[gpu::fragment]` / `#[gpu::vertex]` signature and body for any
/// `dyn` trait object.
fn check_gpu_fn(
    view: &View<'_>,
    sink: &mut Sink<'_, '_>,
    sig_from: usize,
    body_open: usize,
    body_close: usize,
    reported: &mut Reported,
) {
    // 1. Signature (parameters + return type).
    let mut k = sig_from;
    // Bounded: scans `sig_from..body_open`.
    while k < body_open {
        if is_dyn_keyword(view, k)
            && !is_locally_allowed(view, k, "dyn_dispatch_in_hot_loop")
            && reported.record(k)
        {
            sink.report(view.span(k, k + 1), DYN_IN_GPU_SHADER);
        }
        k += 1;
    }

    // 2. Body (skipping nested items for `whole == split`).
    let mut k = body_open + 1;
    // Bounded: `k` strictly increases up to `body_close`.
    while k < body_close {
        if let Some(end) = nested_item_end(view, k) {
            k = (end + 1).min(body_close);
            continue;
        }
        if is_dyn_keyword(view, k)
            && !is_locally_allowed(view, k, "dyn_dispatch_in_hot_loop")
            && reported.record(k)
        {
            sink.report(view.span(k, k + 1), DYN_IN_GPU_SHADER);
        }
        k += 1;
    }
}

/// Checks a CPU function for `dyn` parameters/locals called inside a runtime loop body, and direct
/// `dyn` casts/trait objects inside loops.
fn check_cpu_fn(
    view: &View<'_>,
    sink: &mut Sink<'_, '_>,
    params_from: usize,
    params_to: usize,
    body_from: usize,
    body_to: usize,
    reported: &mut Reported,
) {
    let mut dyn_vars = [""; MAX_DYN_VARS];
    let mut dyn_len = collect_dyn_params(view, params_from, params_to, &mut dyn_vars);

    let mut k = body_from;
    // Bounded: `k` strictly increases up to `body_to`.
    while k < body_to {
        if let Some(end) = nested_item_end(view, k) {
            k = (end + 1).min(body_to);
            continue;
        }
        let Some(tok) = view.tok(k) else { break };
        if tok.in_attr() {
            k += 1;
            continue;
        }

        // Track local `let [mut] <v>: ... dyn ... = ...;` bindings.
        if !tok.after_dot() && !tok.after_colons() && view.is_ident(k, "let") {
            if let Some(name) = parse_dyn_let_binding(view, k, body_to)
                && !dyn_vars[..dyn_len].contains(&name)
                && dyn_len < MAX_DYN_VARS
            {
                dyn_vars[dyn_len] = name;
                dyn_len += 1;
            }
        }

        // Track `for <item> in <dyn_slice>[.iter() | .iter_mut()] { ... }` where `<dyn_slice>` holds `dyn`.
        if !tok.after_dot()
            && !tok.after_colons()
            && !tok.in_impl_hdr()
            && view.is_ident(k, "for")
            && dyn_len > 0
            && let Some(item_name) = view.ident(k + 1)
            && item_name != "const"
            && item_name != "_"
            && view.is_ident(k + 2, "in")
            && let Some(loop_open) = find_loop_body_open(view, k + 3)
            && loop_open < body_to
            && let Some(loop_close) = view.closing(loop_open)
            && iter_uses_dyn_var(view, k + 3, loop_open, &dyn_vars[..dyn_len])
        {
            check_dyn_var_calls_in_range(view, sink, loop_open + 1, loop_close.min(body_to), item_name, reported);
        }

        // Direct `dyn` keyword inside a runtime loop body (`as &dyn Trait`, `Box<dyn Trait>`, ...).
        if tok.in_loop() && is_dyn_keyword(view, k) {
            if !is_locally_allowed(view, k, "dyn_dispatch_in_hot_loop") && reported.record(k) {
                sink.report(view.span(k, k + 1), DYN_IN_LOOP);
            }
            k += 2;
            continue;
        }

        // Calls on a `dyn` parameter or local inside a runtime loop body.
        if tok.in_loop()
            && dyn_len > 0
            && !tok.after_dot()
            && !tok.after_colons()
            && !tok.is_decl_name()
            && let Some(name) = view.ident(k)
            && dyn_vars[..dyn_len].contains(&name)
            && let Some(call_end) = dyn_call_end(view, k, body_to)
        {
            if !is_locally_allowed(view, k, "dyn_dispatch_in_hot_loop") && reported.record(k) {
                sink.report(view.span(k, call_end), DYN_IN_LOOP);
            }
        }

        k += 1;
    }
}

fn check_dyn_var_calls_in_range(
    view: &View<'_>,
    sink: &mut Sink<'_, '_>,
    from: usize,
    to: usize,
    var_name: &str,
    reported: &mut Reported,
) {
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
            && view.is_ident(k, var_name)
            && let Some(call_end) = dyn_call_end(view, k, to)
            && !is_locally_allowed(view, k, "dyn_dispatch_in_hot_loop")
            && reported.record(k)
        {
            sink.report(view.span(k, call_end), DYN_IN_LOOP);
        }
        k += 1;
    }
}

/// If `<var>` at `k` is invoked directly (`var(...)`) or via a method (`var.method(...)`),
/// returns the inclusive end token index of the callee head (`(` or `method`).
fn dyn_call_end(view: &View<'_>, k: usize, limit: usize) -> Option<usize> {
    if k + 1 < limit && view.punct(k + 1, b'(') {
        return Some(k + 1);
    }
    if k + 3 < limit
        && view.punct(k + 1, b'.')
        && !view.pair(k + 1, b'.', b'.')
        && view.ident(k + 2).is_some()
        && view.punct(k + 3, b'(')
    {
        return Some(k + 2);
    }
    None
}

/// Collects parameter names whose declared type contains a `dyn` trait object (`&dyn ...`,
/// `&mut dyn ...`, `&uniq dyn ...`, `Box<dyn ...>`, `&[&dyn ...]`, ...).
fn collect_dyn_params<'u>(
    view: &View<'u>,
    from: usize,
    to: usize,
    out: &mut [&'u str; MAX_DYN_VARS],
) -> usize {
    let mut count = 0usize;
    let mut cur = from;
    // Bounded: advances `cur` strictly past each parameter up to `to`.
    while cur < to && count < MAX_DYN_VARS {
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
        let mut pat = cur;
        while pat < to && matches!(view.ident(pat), Some("mut" | "ref")) {
            pat += 1;
        }
        let param_name = if let Some(name) = view.ident(pat)
            && name != "self"
            && name != "_"
            && view.punct(pat + 1, b':')
            && !view.colons(pat + 1)
        {
            Some(name)
        } else {
            None
        };
        let type_start = if param_name.is_some() { pat + 2 } else { cur };

        // Scan to the next top-level `,` (or `to`).
        let mut end = cur;
        let mut group = 0u32;
        let mut angles = 0u32;
        // Bounded: advances `end` strictly up to `to`.
        while end < to {
            if view.punct(end, b'(') || view.punct(end, b'[') || view.punct(end, b'{') {
                group = group.saturating_add(1);
            } else if view.punct(end, b')') || view.punct(end, b']') || view.punct(end, b'}') {
                group = group.saturating_sub(1);
            } else if group == 0 {
                if view.punct(end, b'<') {
                    angles = angles.saturating_add(1);
                } else if view.punct(end, b'>') && !(end > 0 && view.pair(end - 1, b'-', b'>')) {
                    angles = angles.saturating_sub(1);
                } else if view.punct(end, b',') && angles == 0 {
                    break;
                }
            }
            end += 1;
        }

        if let Some(name) = param_name && range_has_dyn(view, type_start, end) {
            out[count] = name;
            count += 1;
        }
        cur = if end < to { end + 1 } else { to };
    }
    count
}

/// Parses `let [mut] <name>: <type with dyn> = ...;` and returns `<name>`.
fn parse_dyn_let_binding<'u>(view: &View<'u>, let_idx: usize, limit: usize) -> Option<&'u str> {
    let idx = if view.is_ident(let_idx + 1, "mut") { let_idx + 2 } else { let_idx + 1 };
    let name = view.ident(idx)?;
    if name == "_" || !view.punct(idx + 1, b':') || view.colons(idx + 1) {
        return None;
    }
    let mut cur = idx + 2;
    let mut group = 0u32;
    // Bounded: scans type annotation up to `=` / `;` / `limit`.
    while cur < limit {
        if view.punct(cur, b'(') || view.punct(cur, b'[') || view.punct(cur, b'{') {
            group = group.saturating_add(1);
        } else if view.punct(cur, b')') || view.punct(cur, b']') || view.punct(cur, b'}') {
            group = group.saturating_sub(1);
        } else if group == 0 {
            if view.punct(cur, b'=') || view.punct(cur, b';') {
                break;
            }
        }
        if is_dyn_keyword(view, cur) {
            return Some(name);
        }
        cur += 1;
    }
    None
}

fn iter_uses_dyn_var(view: &View<'_>, from: usize, to: usize, dyn_vars: &[&str]) -> bool {
    let mut k = from;
    // Bounded: scans `from..to`.
    while k < to {
        if let Some(tok) = view.tok(k)
            && !tok.after_dot()
            && !tok.after_colons()
            && let Some(ident) = view.ident(k)
            && dyn_vars.contains(&ident)
        {
            return true;
        }
        k += 1;
    }
    false
}

fn range_has_dyn(view: &View<'_>, from: usize, to: usize) -> bool {
    let mut k = from;
    // Bounded: scans `from..to`.
    while k < to {
        if is_dyn_keyword(view, k) {
            return true;
        }
        k += 1;
    }
    false
}

/// True when token `k` is the `dyn` trait-object keyword (`&dyn T`, `&mut dyn T`, `&uniq dyn T`,
/// `&'a dyn T`, `Box<dyn T>`, `as &dyn T`, etc.).
fn is_dyn_keyword(view: &View<'_>, k: usize) -> bool {
    let Some(tok) = view.tok(k) else { return false };
    if tok.in_attr() || tok.after_dot() || tok.after_colons() || tok.is_decl_name() {
        return false;
    }
    if !view.is_ident(k, "dyn") {
        return false;
    }
    // Must be followed by a trait name or `(` / `::` (path like `dyn ::core::fmt::Display`).
    let next_ok = view.ident(k + 1).is_some() || view.colons(k + 1) || view.punct(k + 1, b'(');
    if !next_ok || k == 0 {
        return false;
    }
    // Preceded by `&`, `mut`, `uniq`, `const`, `<`, `(`, `[`, `,`, `:`, `as`, or a lifetime `'a`.
    matches!(view.kind(k - 1), Some(K::Life | K::P(b'&' | b'<' | b'(' | b'[' | b',' | b':' | b'+')))
        || matches!(view.ident(k - 1), Some("mut" | "uniq" | "const" | "as"))
}

#[cfg(test)]
mod tests {
    use blaze_own::String as OwnString;

    use crate::rules::tests::{FILE, found, none};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint, show_message};

    const R: Rule = Rule::DynDispatchInHotLoop;

    #[test]
    fn registration_metadata() {
        assert!(R.name() == "dyn-dispatch-in-hot-loop");
        assert!(Rule::from_name("dyn-dispatch-in-hot-loop") == Some(R));
        assert!(R.lint() == Some("dyn_dispatch_in_hot_loop"));
        assert!(Rule::from_lint("dyn_dispatch_in_hot_loop") == Some(R));
        assert!(Template::DynDispatchInHotLoop.rule() == R);
        assert!(!R.typed());
        assert!(crate::pgo::is_perf_rule(R));

        let allow = RootMarks::read("#![allow(blaze::dyn_dispatch_in_hot_loop)]\nfn f() {}");
        assert!(allow.levels(Step::Suggest.levels()).of(R) == Level::Off);
        let deny = RootMarks::read("#![deny(blaze::dyn_dispatch_in_hot_loop)]\nfn f() {}");
        assert!(deny.rules(Step::Rust.rules()).runs(R));
        assert!(deny.levels(Step::Rust.levels()).of(R) == Level::Error);
    }

    #[test]
    fn flags_dyn_dispatch_in_loops_and_gpu_shaders() {
        assert!(
            found(R, "fn run(xs: &[u32], f: &dyn Fn(u32)) { for &x in xs { f(x); } }", FILE)
                == [("dyn-in-loop", "f(")]
        );
        assert!(
            found(R, "fn step(xs: &[u32], h: &mut dyn Handler) { for &x in xs { h.handle(x); } }", FILE)
                == [("dyn-in-loop", "h.handle")]
        );
        assert!(
            found(R, "fn step(xs: &[u32], h: &uniq dyn Handler) { while next() { h.tick(); } }", FILE)
                == [("dyn-in-loop", "h.tick")]
        );
        assert!(
            found(R, "fn run(xs: &[Item]) { for x in xs { let obj: &dyn Draw = x as &dyn Draw; draw(obj); } }", FILE)
                == [("dyn-in-loop", "dyn Draw"), ("dyn-in-loop", "dyn Draw")]
        );
        assert!(
            found(R, "fn run(hs: &[Box<dyn Op>]) { for h in hs { h.apply(); } }", FILE)
                == [("dyn-in-loop", "h.apply")]
        );
        assert!(
            found(R, "#[gpu::kernel]\nfn k(h: &dyn Op) { h.apply(); }", FILE)
                == [("dyn-in-gpu-shader", "dyn Op")]
        );
        assert!(
            found(R, "#[gpu::fragment]\nfn frag() { let _: Box<dyn Material> = make(); }", FILE)
                == [("dyn-in-gpu-shader", "dyn Material")]
        );
        assert!(
            found(R, "#[gpu::vertex]\nfn vert(v: &uniq dyn Vertex) { v.pos(); }", FILE)
                == [("dyn-in-gpu-shader", "dyn Vertex")]
        );

        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn run(xs: &[u32], f: &dyn Fn(u32)) { for &x in xs { f(x); } }";
        let only = RuleSet::only(&[R]);
        let mut out = Findings::new_in(alloc);
        assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
        assert!(out.list.len() == 1);
        let mut msg = OwnString::new_in(alloc);
        show_message(&only, src, &out, &out.list[0], &mut msg);
        assert!(msg.as_str().contains("VariantPatTy"), "msg: {}", msg.as_str());
        assert!(msg.as_str().contains("for const"), "msg: {}", msg.as_str());
    }

    #[test]
    fn skips_generics_enums_cold_dyn_for_const_allows_and_tests() {
        none(
            R,
            &[
                // Static generic dispatch in a loop: zero warnings.
                "fn run<F: Fn(u32)>(xs: &[u32], f: F) { for &x in xs { f(x); } }",
                // Enum dispatch in a loop: zero warnings.
                "fn run(xs: &[Shape]) { for s in xs { match s { Shape::Circle(r) => area(r) } } }",
                // `dyn` parameter called once outside any loop (cold boundary).
                "fn setup(h: &dyn Handler) { h.init(); }",
                // Comptime `for const` unroll is not a runtime loop.
                "fn unroll(f: &dyn Fn(u32)) { for const i in 0..4 { f(i); } }",
                // Nested non-GPU helper inside GPU kernel does not inherit GPU shader status.
                "#[gpu::kernel]\nfn k() { fn cpu(h: &dyn Handler) { h.init(); } }",
                // Local allows.
                "#[allow(blaze::dyn_dispatch_in_hot_loop)]\nfn run(xs: &[u32], f: &dyn Fn(u32)) { for &x in xs { f(x); } }",
                "fn run(xs: &[u32], f: &dyn Fn(u32)) { #[expect(blaze::dyn_dispatch_in_hot_loop, reason = \"plugin\")] for &x in xs { f(x); } }",
                "#![allow(blaze::dyn_dispatch_in_hot_loop)]\n#[gpu::kernel]\nfn k(h: &dyn Op) { h.apply(); }",
                // Test code is exempt.
                "#[test]\nfn t() { fn run(xs: &[u32], f: &dyn Fn(u32)) { for &x in xs { f(x); } } }",
                "#[cfg(test)]\nmod tests { fn run(xs: &[u32], f: &dyn Fn(u32)) { for &x in xs { f(x); } } }",
            ],
        );

        assert!(
            found(
                R,
                "fn run(xs: &[u32], f: &dyn Fn(u32)) { for &x in xs { f(x); } }",
                Scope::file(TestBits::CFG, false, false),
            )
            .is_empty()
        );
    }
}
