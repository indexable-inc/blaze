#![blaze::spelling_table = "GPU shader attribute and RayQuery method spellings checked by the token-level branch-divergent-inner-loop lint"]
//! `branch-divergent-inner-loop` (`blaze::branch_divergent_inner_loop`): inside functions
//! annotated with `#[gpu::kernel]` or `#[gpu::fragment]`, warns on unbounded or data-dependent
//! `while` and `loop` constructs that cause warp/wavefront divergence across GPU lanes.
//!
//! Carefully allows:
//! - bounded `for` loops (`for _ in 0..CONST`),
//! - `RayQuery::proceed()` traversal loops (`while rq.proceed() { ... }`,
//!   `while RayQuery::proceed(&mut rq) { ... }`),
//! - nested non-shader helper functions (`whole == split`),
//! - test code (`TestBits::ANY`) and `#[allow(blaze::branch_divergent_inner_loop)]` /
//!   `#[expect(blaze::branch_divergent_inner_loop)]` /
//!   `#![allow(blaze::branch_divergent_inner_loop)]`.

use crate::rules::scope_track::is_locally_allowed;
use crate::rules::{Kind, Module, Sink, View, find_fn_parts, find_loop_body_open, fn_has_gpu_attr, nested_item_end};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::BranchDivergentInnerLoop,
    template: Template::BranchDivergentInnerLoop,
    name: "branch-divergent-inner-loop",
    lint: "branch_divergent_inner_loop",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "branch-divergent-inner-loop",
        message: "unbounded or data-dependent `while`/`loop` inside a GPU shader causes \
                  warp/wavefront divergence: use a bounded `for` loop, branchless selection, or \
                  `gpu::worklist::Worklist` wave compaction \
                  (`#[allow(blaze::branch_divergent_inner_loop)]` to silence)",
    }],
    check,
};

const BRANCH_DIVERGENT_INNER_LOOP: u8 = 0;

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
            && fn_has_gpu_attr(view, i, &["kernel", "fragment"])
            && let Some((_po, _pc, body_open, body_close)) = find_fn_parts(view, i)
        {
            check_shader_body(view, sink, body_open + 1, body_close);
        }
        i += 1;
    }
}

fn check_shader_body(view: &View<'_>, sink: &mut Sink<'_, '_>, from: usize, to: usize) {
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
            && let Some(word) = view.ident(k)
        {
            match word {
                "while" => {
                    if let Some(body_open) = find_loop_body_open(view, k + 1)
                        && body_open < to
                        && !is_ray_query_proceed(view, k + 1, body_open)
                        && !is_locally_allowed(view, k, "branch_divergent_inner_loop")
                    {
                        sink.report(view.span(k, body_open - 1), BRANCH_DIVERGENT_INNER_LOOP);
                    }
                }
                "loop" => {
                    if k + 1 < to
                        && view.punct(k + 1, b'{')
                        && !is_locally_allowed(view, k, "branch_divergent_inner_loop")
                    {
                        sink.report(view.span(k, k), BRANCH_DIVERGENT_INNER_LOOP);
                    }
                }
                _ => {}
            }
        }
        k += 1;
    }
}

/// Returns true when a `while` condition (`from..to`) is a `RayQuery::proceed()` traversal loop
/// (e.g. `while rq.proceed() { ... }` or `while RayQuery::proceed(&mut rq) { ... }`).
fn is_ray_query_proceed(view: &View<'_>, from: usize, to: usize) -> bool {
    let mut k = from;
    // Bounded: scans `from..to` once.
    while k < to {
        if view.is_ident(k, "proceed") && k + 1 < to && view.punct(k + 1, b'(') {
            if view.tok(k).is_some_and(|t| t.after_dot()) {
                return true;
            }
            if k >= 3 && view.colons(k - 2) && view.is_ident(k - 3, "RayQuery") {
                return true;
            }
        }
        k += 1;
    }
    false
}

#[cfg(test)]
mod tests {
    use blaze_own::String as OwnString;

    use crate::rules::tests::{FILE, found, none};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint, show_message};

    const R: Rule = Rule::BranchDivergentInnerLoop;

    #[test]
    fn registration_metadata() {
        assert!(R.name() == "branch-divergent-inner-loop");
        assert!(Rule::from_name("branch-divergent-inner-loop") == Some(R));
        assert!(R.lint() == Some("branch_divergent_inner_loop"));
        assert!(Rule::from_lint("branch_divergent_inner_loop") == Some(R));
        assert!(Template::BranchDivergentInnerLoop.rule() == R);
        assert!(!R.typed());
        assert!(crate::pgo::is_perf_rule(R));

        let allow = RootMarks::read("#![allow(blaze::branch_divergent_inner_loop)]\nfn f() {}");
        assert!(allow.levels(Step::Suggest.levels()).of(R) == Level::Off);
        let deny = RootMarks::read("#![deny(blaze::branch_divergent_inner_loop)]\nfn f() {}");
        assert!(deny.rules(Step::Rust.rules()).runs(R));
        assert!(deny.levels(Step::Rust.levels()).of(R) == Level::Error);
    }

    #[test]
    fn flags_while_and_loop_in_gpu_kernels_and_fragments() {
        assert!(
            found(R, "#[gpu::kernel]\nfn march(mut d: f32) { while d < 100.0 { d += step(d); } }", FILE)
                == [("branch-divergent-inner-loop", "while d < 100.0")]
        );
        assert!(
            found(R, "#[gpu::fragment]\nfn shade(mut n: u32) { loop { if n == 0 { break; } n -= 1; } }", FILE)
                == [("branch-divergent-inner-loop", "loop")]
        );
        assert!(
            found(
                R,
                "#[gpu::kernel(workgroup = 64)]\nfn work(mut i: u32) { while i > 0 { i -= 1; } }",
                FILE
            ) == [("branch-divergent-inner-loop", "while i > 0")]
        );

        let alloc = blaze_own::testing::heap().alloc();
        let src = "#[gpu::kernel]\nfn k(mut x: u32) { while x > 0 { x -= 1; } }";
        let only = RuleSet::only(&[R]);
        let mut out = Findings::new_in(alloc);
        assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
        assert!(out.list.len() == 1);
        let mut msg = OwnString::new_in(alloc);
        show_message(&only, src, &out, &out.list[0], &mut msg);
        assert!(msg.as_str().contains("divergence"), "msg: {}", msg.as_str());
        assert!(msg.as_str().contains("gpu::worklist::Worklist"), "msg: {}", msg.as_str());
    }

    #[test]
    fn allows_bounded_for_ray_query_proceed_cpu_code_allows_and_tests() {
        none(
            R,
            &[
                // Bounded `for` loops are uniform/unrollable.
                "#[gpu::kernel]\nfn blur() { for i in 0..16 { accum(i); } }",
                "#[gpu::fragment]\nfn shade() { for _ in 0..MAX_STEPS { step(); } }",
                // Hardware `RayQuery::proceed()` traversal loops are allowed.
                "#[gpu::fragment]\nfn trace(mut rq: RayQuery) { while rq.proceed() { hit(&rq); } }",
                "#[gpu::kernel]\nfn trace(mut rq: RayQuery) { while RayQuery::proceed(&mut rq) { hit(&rq); } }",
                // CPU functions (not GPU kernel/fragment) are untouched.
                "fn cpu_loop(mut n: u32) { while n > 0 { n -= 1; } loop { break; } }",
                // Nested non-shader helper does not inherit `#[gpu::kernel]`.
                "#[gpu::kernel]\nfn k() { fn helper(mut n: u32) { while n > 0 { n -= 1; } } helper(4); }",
                // Local allows.
                "#[allow(blaze::branch_divergent_inner_loop)]\n#[gpu::kernel]\nfn k(mut x: u32) { while x > 0 { x -= 1; } }",
                "#[gpu::fragment]\nfn f(mut x: u32) { #[expect(blaze::branch_divergent_inner_loop, reason = \"convergent\")] while x > 0 { x -= 1; } }",
                "#![allow(blaze::branch_divergent_inner_loop)]\n#[gpu::kernel]\nfn k() { loop { break; } }",
                // Test code is exempt.
                "#[test]\nfn t() { #[gpu::kernel] fn k() { loop { break; } } }",
                "#[cfg(test)]\nmod tests { #[gpu::kernel] fn k(mut n: u32) { while n > 0 { n -= 1; } } }",
            ],
        );

        assert!(
            found(
                R,
                "#[gpu::kernel]\nfn k() { loop { break; } }",
                Scope::file(TestBits::CFG, false, false),
            )
            .is_empty()
        );
    }
}
