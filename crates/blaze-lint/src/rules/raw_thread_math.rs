#![blaze::spelling_table = "GPU kernel attribute, thread coordinate, and barrier spellings checked by the token-level raw-thread-math lint"]
//! `raw-thread-math` (`blaze::raw_thread_math`): inside functions annotated with `#[gpu::kernel]`
//! or taking a `Thread` parameter, warns on raw thread-index stride arithmetic
//! (`global().x * ... + ...`, `global().y * ... + ...`, `local().x * ... + ...`,
//! `thread_id * ...`) and raw `workgroup_barrier()` calls outside `SharedWrite::barrier()`.
//!
//! Suggests typed `gpu::Chunks`, `gpu::Tiles`, `gpu::layout::Layout`, and phased
//! `SharedWrite -> .barrier() -> SharedRead`.
//!
//! Exempt in test code (`TestBits::ANY`) and locally suppressible with
//! `#[allow(blaze::raw_thread_math)]` / `#[expect(blaze::raw_thread_math)]` /
//! `#![allow(blaze::raw_thread_math)]`.

use crate::rules::scope_track::{is_locally_allowed, path_start};
use crate::rules::{Kind, Module, Sink, View, find_fn_parts, fn_has_gpu_attr, nested_item_end};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::RawThreadMath,
    template: Template::RawThreadMath,
    name: "raw-thread-math",
    lint: "raw_thread_math",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[
        Kind {
            name: "raw-thread-index",
            message: "raw thread-index stride arithmetic in a GPU kernel is error-prone and hides \
                      memory layout: use typed `gpu::Chunks`, `gpu::Tiles`, or \
                      `gpu::layout::Layout` instead (`#[allow(blaze::raw_thread_math)]` to silence)",
        },
        Kind {
            name: "raw-workgroup-barrier",
            message: "raw `workgroup_barrier()` outside phased shared memory risks data races and \
                      barrier deadlocks: use phased `SharedWrite -> .barrier() -> SharedRead` \
                      (`#[allow(blaze::raw_thread_math)]` to silence)",
        },
    ],
    check,
};

const RAW_THREAD_INDEX: u8 = 0;
const RAW_WORKGROUP_BARRIER: u8 = 1;

pub(crate) fn check(view: &View<'_>, sink: &mut Sink<'_, '_>) {
    let len = view.len();
    let mut i = 0usize;
    // Bounded: advances `i` by 1 each iteration up to `len`.
    while i < len {
        if let Some(tok) = view.tok(i)
            && !tok.in_attr()
            && !tok.after_dot()
            && !tok.after_colons()
            && view.is_ident(i, "fn")
            && let Some((params_open, params_close, body_open, body_close)) = find_fn_parts(view, i)
        {
            let is_kernel = fn_has_gpu_attr(view, i, &["kernel"])
                || params_take_thread(view, params_open + 1, params_close);
            if is_kernel {
                check_kernel_body(view, sink, body_open + 1, body_close);
            }
        }
        i += 1;
    }
}

/// Returns true when any parameter type in `from..to` mentions `Thread` (e.g. `t: Thread`,
/// `tid: gpu::Thread`, `t: &Thread`).
fn params_take_thread(view: &View<'_>, from: usize, to: usize) -> bool {
    let mut in_type = false;
    let mut group = 0u32;
    let mut k = from;
    // Bounded: scans `from..to` once.
    while k < to {
        if view.punct(k, b'(') || view.punct(k, b'[') || view.punct(k, b'{') {
            group = group.saturating_add(1);
        } else if view.punct(k, b')') || view.punct(k, b']') || view.punct(k, b'}') {
            group = group.saturating_sub(1);
        } else if group == 0 {
            if view.punct(k, b':') && !view.colons(k) {
                in_type = true;
            } else if view.punct(k, b',') {
                in_type = false;
            }
        }
        if in_type && view.is_ident(k, "Thread") && !view.tok(k).is_some_and(|t| t.after_dot()) {
            return true;
        }
        k += 1;
    }
    false
}

fn check_kernel_body(view: &View<'_>, sink: &mut Sink<'_, '_>, from: usize, to: usize) {
    let mut k = from;
    // Bounded: `k` strictly increases up to `to`.
    while k < to {
        if let Some(end) = nested_item_end(view, k) {
            k = (end + 1).min(to);
            continue;
        }
        if let Some(tok) = view.tok(k)
            && !tok.in_attr()
            && !tok.is_decl_name()
            && let Some(word) = view.ident(k)
        {
            match word {
                // `global().x * ... + ...`, `global().y * ... + ...`, `local().x * ... + ...`
                "global" | "local" => {
                    if let Some(end) = match_coord_stride(view, k, to) {
                        if !is_locally_allowed(view, k, "raw_thread_math") {
                            sink.report(view.span(k, end), RAW_THREAD_INDEX);
                        }
                        k = end + 1;
                        continue;
                    }
                }
                // `thread_id * ...`
                "thread_id" if !tok.after_dot() && !tok.after_colons() => {
                    let star = k + 1;
                    if star < to && view.punct(star, b'*') && !view.pair(star, b'*', b'=') {
                        if !is_locally_allowed(view, k, "raw_thread_math") {
                            sink.report(view.span(k, star), RAW_THREAD_INDEX);
                        }
                        k = star + 1;
                        continue;
                    }
                }
                // Raw `workgroup_barrier()` (not a `.barrier()` method on `SharedWrite`).
                "workgroup_barrier" if !tok.after_dot() => {
                    if k + 2 < to && view.punct(k + 1, b'(') && view.punct(k + 2, b')') {
                        if !is_locally_allowed(view, k, "raw_thread_math") {
                            let start = path_start(view, k);
                            sink.report(view.span(start, k + 2), RAW_WORKGROUP_BARRIER);
                        }
                        k += 3;
                        continue;
                    }
                }
                _ => {}
            }
        }
        k += 1;
    }
}

/// Matches `(global | local)().(x | y | z) * ... + ...` within one statement, returning the token
/// index of `+`.
fn match_coord_stride(view: &View<'_>, k: usize, limit: usize) -> Option<usize> {
    if k + 6 >= limit {
        return None;
    }
    if !view.punct(k + 1, b'(') || !view.punct(k + 2, b')') || !view.punct(k + 3, b'.') {
        return None;
    }
    if !matches!(view.ident(k + 4), Some("x" | "y" | "z")) {
        return None;
    }
    let star = k + 5;
    if !view.punct(star, b'*') || view.pair(star, b'*', b'=') {
        return None;
    }
    // Look ahead within the same statement for `+` (outside `+=`).
    let mut j = star + 1;
    let mut group = 0u32;
    // Bounded: scans up to `limit` or statement terminator `;` / `}`.
    while j < limit {
        if view.punct(j, b'(') || view.punct(j, b'[') || view.punct(j, b'{') {
            group = group.saturating_add(1);
        } else if view.punct(j, b')') || view.punct(j, b']') || view.punct(j, b'}') {
            if group == 0 {
                // Allow `(global().y * stride) + x` when the outer paren closes right before `+`.
                if view.punct(j, b')') && j + 1 < limit && view.punct(j + 1, b'+') && !view.pair(j + 1, b'+', b'=') {
                    return Some(j + 1);
                }
                return None;
            }
            group = group.saturating_sub(1);
        } else if group == 0 {
            if view.punct(j, b';') || view.punct(j, b',') {
                return None;
            }
            if view.punct(j, b'+') && !view.pair(j, b'+', b'=') {
                return Some(j);
            }
        }
        j += 1;
    }
    None
}

#[cfg(test)]
mod tests {
    use blaze_own::String as OwnString;

    use crate::rules::tests::{FILE, found, none};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint, show_message};

    const R: Rule = Rule::RawThreadMath;

    #[test]
    fn registration_metadata() {
        assert!(R.name() == "raw-thread-math");
        assert!(Rule::from_name("raw-thread-math") == Some(R));
        assert!(R.lint() == Some("raw_thread_math"));
        assert!(Rule::from_lint("raw_thread_math") == Some(R));
        assert!(Template::RawThreadMath.rule() == R);
        assert!(!R.typed());
        assert!(crate::pgo::is_perf_rule(R));

        let allow = RootMarks::read("#![allow(blaze::raw_thread_math)]\nfn f() {}");
        assert!(allow.levels(Step::Suggest.levels()).of(R) == Level::Off);
        let deny = RootMarks::read("#![deny(blaze::raw_thread_math)]\nfn f() {}");
        assert!(deny.rules(Step::Rust.rules()).runs(R));
        assert!(deny.levels(Step::Rust.levels()).of(R) == Level::Error);
    }

    #[test]
    fn flags_raw_thread_math_and_raw_barriers_in_kernels() {
        assert!(
            found(
                R,
                "#[gpu::kernel]\nfn saxpy(t: Thread, w: u32) { let idx = t.global().y * w + t.global().x; }",
                FILE
            ) == [("raw-thread-index", "global().y * w +")]
        );
        assert!(
            found(
                R,
                "#[gpu::kernel]\nfn tile(t: Thread, stride: u32) { let i = t.local().x * stride + 1; }",
                FILE
            ) == [("raw-thread-index", "local().x * stride +")]
        );
        assert!(
            found(
                R,
                "fn helper(tid: gpu::Thread, stride: u32) { let thread_id = tid.global().x; let off = thread_id * stride; }",
                FILE
            ) == [("raw-thread-index", "thread_id *")]
        );
        assert!(
            found(
                R,
                "#[gpu::kernel]\nfn matmul(t: Thread) { workgroup_barrier(); }",
                FILE
            ) == [("raw-workgroup-barrier", "workgroup_barrier()")]
        );
        assert!(
            found(
                R,
                "#[gpu::kernel(workgroup = 256)]\nfn matmul(t: Thread) { gpu::workgroup_barrier(); }",
                FILE
            ) == [("raw-workgroup-barrier", "gpu::workgroup_barrier()")]
        );

        let alloc = blaze_own::testing::heap().alloc();
        let src = "#[gpu::kernel]\nfn k(t: Thread) { let _ = t.global().x * 4 + 1; workgroup_barrier(); }";
        let only = RuleSet::only(&[R]);
        let mut out = Findings::new_in(alloc);
        assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
        assert!(out.list.len() == 2);
        let mut msg0 = OwnString::new_in(alloc);
        show_message(&only, src, &out, &out.list[0], &mut msg0);
        assert!(msg0.as_str().contains("gpu::Tiles"), "msg0: {}", msg0.as_str());
        assert!(msg0.as_str().contains("gpu::layout::Layout"), "msg0: {}", msg0.as_str());
        let mut msg1 = OwnString::new_in(alloc);
        show_message(&only, src, &out, &out.list[1], &mut msg1);
        assert!(msg1.as_str().contains("SharedWrite"), "msg1: {}", msg1.as_str());
        assert!(msg1.as_str().contains("SharedRead"), "msg1: {}", msg1.as_str());
    }

    #[test]
    fn skips_typed_layouts_phased_barriers_non_kernels_allows_and_tests() {
        none(
            R,
            &[
                // Typed chunks/tiles and phased SharedWrite::barrier().
                "#[gpu::kernel]\nfn saxpy(t: Thread, xs: gpu::Chunks<f32>, shared: SharedWrite<f32>) { let read = shared.barrier(); let _ = (t, xs, read); }",
                // Non-kernel CPU function without `Thread` parameter.
                "fn cpu_stride(thread_id: usize, stride: usize) -> usize { workgroup_barrier(); thread_id * stride }",
                // Nested non-kernel helper inside a kernel does not inherit `#[gpu::kernel]`.
                "#[gpu::kernel]\nfn k() { fn cpu(thread_id: usize) -> usize { thread_id * 4 } let _ = cpu(1); }",
                // Local allows.
                "#[allow(blaze::raw_thread_math)]\n#[gpu::kernel]\nfn k(t: Thread) { workgroup_barrier(); }",
                "#[gpu::kernel]\nfn k(t: Thread, w: u32) { #[expect(blaze::raw_thread_math, reason = \"custom layout\")] let _ = t.global().x * w + 1; }",
                "#![allow(blaze::raw_thread_math)]\n#[gpu::kernel]\nfn k(t: Thread) { workgroup_barrier(); }",
                // Test code is exempt.
                "#[test]\nfn t() { fn k(t: Thread) { workgroup_barrier(); } }",
                "#[cfg(test)]\nmod tests { #[gpu::kernel] fn k(t: Thread) { workgroup_barrier(); } }",
            ],
        );

        assert!(
            found(
                R,
                "#[gpu::kernel]\nfn k(t: Thread) { workgroup_barrier(); }",
                Scope::file(TestBits::CFG, false, false),
            )
            .is_empty()
        );
    }
}
