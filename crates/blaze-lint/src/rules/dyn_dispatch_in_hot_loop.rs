#![blaze::spelling_table = "dyn keyword and GPU shader attribute spellings checked by the token-level dyn-dispatch-in-hot-loop lint"]
//! `dyn-dispatch-in-hot-loop` (`blaze::dyn_dispatch_in_hot_loop`): warns on `dyn` trait-object
//! casts, parameters, or locals (`&dyn ...`, `&mut dyn ...`, `&uniq dyn ...`, `Box<dyn ...>`)
//! used or called inside a `for`/`while`/`loop` body, or anywhere inside `#[gpu::kernel]` /
//! `#[gpu::fragment]` / `#[gpu::vertex]`.
//!
//! Explains that indirect vtable dispatch defeats inlining, SIMD vectorization, and GPU execution,
//! suggesting an `enum` and `match`, generic `<F: Fn(...)>`, or `inline for` over reflected fields.
//!
//! Exempt in test code (`TestBits::ANY`) and locally suppressible with
//! `#[allow(blaze::dyn_dispatch_in_hot_loop)]` / `#[expect(blaze::dyn_dispatch_in_hot_loop)]` /
//! `#![allow(blaze::dyn_dispatch_in_hot_loop)]`.

use crate::engine::K;
use blaze_hash::cap::Map;
use blaze_own::{Alloc, DropWith, cap::Vec};

use crate::rules::scope_track::is_locally_allowed;
use crate::rules::{Kind, Module, Sink, View, find_fn_parts, find_loop_body_open, fn_has_gpu_attr, nested_item_end};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::DynDispatchInHotLoop,
    template: Template::DynDispatchInHotLoop,
    name: "dyn-dispatch-in-hot-loop",
    lint: "dyn_dispatch_in_hot_loop",
    version: 13,
    exempt: TestBits::ANY,
    kinds: &[
        Kind {
            name: "dyn-in-loop",
            message: "dynamic dispatch (`dyn` trait object) inside a loop defeats inlining and \
                      SIMD vectorization: use an `enum` with `match`, a generic \
                      `<F: Fn(...)>`, or `inline for` over reflected fields",
        },
        Kind {
            name: "dyn-in-gpu-shader",
            message: "dynamic dispatch (`dyn` trait object) cannot execute on GPU and defeats \
                      inlining: use an `enum` with `match`, a generic `<F: Fn(...)>`, or \
                      `inline for` over reflected fields",
        },
    ],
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

struct Frame<'u> {
    sig_from: usize,
    open: usize,
    close: usize,
    skip_to: usize,
    gpu: bool,
    vars: [&'u str; MAX_DYN_VARS],
    vars_len: usize,
}

pub(crate) struct Stream<'u> {
    frames: Vec<Frame<'u>>,
    // (function, binding) -> (open, close). No scan through every nested
    // loop for each identifier. A nested same-name interval is redundant.
    loops: Map<(usize, &'u str), (usize, usize)>,
    reported: Reported,
}

impl<'u> Stream<'u> {
    pub(crate) fn new() -> Self {
        Self { frames: Vec::new(), loops: Map::new(), reported: Reported::new() }
    }

    pub(crate) fn finish(self, alloc: Alloc<'_>) {
        self.frames.drop_with(alloc);
        self.loops.drop_with(alloc);
    }

    pub(crate) fn token(&mut self, view: &View<'u, '_>, sink: &mut Sink<'_, '_>, i: usize) {
        while self.frames.last().is_some_and(|frame| i >= frame.close) {
            self.frames.pop();
        }
        let Some(tok) = view.tok(i) else { return };
        if tok.in_attr() || tok.in_comptime() {
            return;
        }
        let dyn_token = is_dyn_keyword(view, i);
        let mut kind = (tok.in_loop() && dyn_token).then_some((DYN_IN_LOOP, i + 1));
        if let Some(frame) = self.frames.last_mut() {
            if frame.gpu && i >= frame.sig_from && i < frame.open && dyn_token {
                kind = Some((DYN_IN_GPU_SHADER, i + 1));
            } else if i > frame.open && i >= frame.skip_to {
                if let Some(end) = nested_item_end(view, i) {
                    frame.skip_to = end + 1;
                } else if frame.gpu && dyn_token {
                    kind = Some((DYN_IN_GPU_SHADER, i + 1));
                } else if !frame.gpu {
                    if !tok.after_dot() && !tok.after_colons() {
                        if view.is_ident(i, "let") && frame.vars_len < MAX_DYN_VARS {
                            if let Some(name) = parse_dyn_let_binding(view, i, frame.close) {
                                if !frame.vars[..frame.vars_len].contains(&name) {
                                    frame.vars[frame.vars_len] = name;
                                    frame.vars_len += 1;
                                }
                            }
                        }
                        if frame.vars_len > 0 && super::func_scan::is_for_loop_start(view, i)
                            && view.is_ident(i + 2, "in")
                        {
                            let item = view.ident(i + 1).filter(|name| *name != "_");
                            let body = find_loop_body_open(view, i + 3)
                                .filter(|&open| open < frame.close)
                                .and_then(|open| view.closing(open).map(|close| (open, close)));
                            if let (Some(item), Some((open, close))) = (item, body) {
                                let key = (frame.open, item);
                                if !self.loops.get(&key).is_some_and(|&(_, end)| end >= close)
                                    && frame.vars.get(..frame.vars_len)
                                        .is_some_and(|vars| iter_uses_dyn_var(view, i + 3, open, vars))
                                {
                                    with alloc = sink.alloc {
                                        let _previous = self.loops.insert(key, (open, close.min(frame.close)));
                                    }
                                }
                            }
                        }
                        if let Some(name) = view.ident(i).filter(|_| !tok.is_decl_name()) {
                            let iteration_end = self.loops.get(&(frame.open, name)).and_then(|&(open, close)| {
                                (i > open && i < close).then(|| dyn_call_end(view, i, close)).flatten()
                            });
                            let end = iteration_end.or_else(|| {
                                if tok.in_loop() && frame.vars[..frame.vars_len].contains(&name) {
                                    dyn_call_end(view, i, frame.close)
                                } else {
                                    None
                                }
                            });
                            if let Some(end) = end {
                                kind = Some((DYN_IN_LOOP, end));
                            }
                        }
                    }
                    if tok.in_loop() && dyn_token {
                        frame.skip_to = i + 2;
                        if kind.is_none() {
                            kind = Some((DYN_IN_LOOP, i + 1));
                        }
                    }
                }
            }
        }
        if let Some((kind, end)) = kind {
            if !is_locally_allowed(view, i, "dyn_dispatch_in_hot_loop") && self.reported.record(i) {
                sink.report(view.span(i, end), kind);
            }
        }
        if !tok.after_dot() && !tok.after_colons() && view.is_ident(i, "fn") {
            let Some((params_open, params_close, open, close)) = find_fn_parts(view, i) else { return };
            let gpu = fn_has_gpu_attr(view, i, &["kernel", "fragment", "vertex"]);
            let mut vars = [""; MAX_DYN_VARS];
            let vars_len = if gpu { 0 } else { collect_dyn_params(view, params_open + 1, params_close, &mut vars) };
            with alloc = sink.alloc {
                self.frames.push(Frame { sig_from: params_open + 1, open, close, skip_to: 0, gpu, vars, vars_len });
            }
        }
    }
}

/// If `<var>` at `k` is invoked directly (`var(...)`) or via a method (`var.method(...)`),
/// returns the inclusive end token index of the callee head (`(` or `method`).
fn dyn_call_end(view: &View<'_, '_>, k: usize, limit: usize) -> Option<usize> {
    if k + 1 < limit && view.punct(k + 1, b'(') {
        return Some(k + 1);
    }
    if view.after_pipe(k) && crate::loop_tokens::terminal_target(view, k) {
        return Some(k);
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
    view: &View<'u, '_>,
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
        let param_name = view.ident(pat).filter(|name| {
            !matches!(*name, "self" | "_") && view.punct(pat + 1, b':') && !view.colons(pat + 1)
        });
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

        if let Some(name) = param_name.filter(|_| range_has_dyn(view, type_start, end)) {
            out[count] = name;
            count += 1;
        }
        cur = if end < to { end + 1 } else { to };
    }
    count
}

/// Parses `let [mut] <name>: <type with dyn> = ...;` and returns `<name>`.
fn parse_dyn_let_binding<'u>(view: &View<'u, '_>, let_idx: usize, limit: usize) -> Option<&'u str> {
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

fn iter_uses_dyn_var(view: &View<'_, '_>, from: usize, to: usize, dyn_vars: &[&str]) -> bool {
    let mut k = from;
    // Bounded: scans `from..to`.
    while k < to {
        if view.tok(k).is_some_and(|tok| !tok.after_dot() && !tok.after_colons())
            && view.ident(k).is_some_and(|ident| dyn_vars.contains(&ident))
        {
            return true;
        }
        k += 1;
    }
    false
}

fn range_has_dyn(view: &View<'_, '_>, from: usize, to: usize) -> bool {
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
fn is_dyn_keyword(view: &View<'_, '_>, k: usize) -> bool {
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
    use crate::rules::tests::{FILE, found, message, none};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint};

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
    fn piped_dispatch_tracks_nested_and_expired_bindings() {
        let text = "fn run(fs: &[&dyn Fn(u32)], h: &dyn Fn(u32)) {
            for f in fs { for g in fs { x |> f; x |> g; } x |> h;
                comptime { x |> f; } let callback = h; }
            loop { x |> f; x |> h::other; }
        }";
        assert_eq!(found(R, text, FILE), [("dyn-in-loop", "f"), ("dyn-in-loop", "g"), ("dyn-in-loop", "h")]);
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
        let msg = message(&only, src, &out, &out.list[0]);
        assert!(msg.as_str().contains("`match`"), "msg: {}", msg.as_str());
        assert!(msg.as_str().contains("inline for"), "msg: {}", msg.as_str());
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
