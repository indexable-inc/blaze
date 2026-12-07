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

use blaze_own::{Alloc, DropWith, cap::Vec};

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
};

const BRANCH_DIVERGENT_INNER_LOOP: u8 = 0;

struct Frame {
    open: usize,
    close: usize,
    skip_to: usize,
}

struct WhileHeader {
    at: usize,
    end: usize,
    ray_query: bool,
}

pub(crate) struct Stream {
    frames: Vec<Frame>,
    headers: Vec<WhileHeader>,
}

impl Stream {
    pub(crate) fn new() -> Self {
        Self { frames: Vec::new(), headers: Vec::new() }
    }

    pub(crate) fn finish(self, alloc: Alloc<'_>) {
        self.frames.drop_with(alloc);
        self.headers.drop_with(alloc);
    }

    pub(crate) fn token(&mut self, view: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize) {
        while self.frames.last().is_some_and(|frame| i >= frame.close) {
            self.frames.pop();
        }
        while self.headers.last().is_some_and(|header| i >= header.end) {
            let Some(header) = self.headers.pop() else { break };
            if !header.ray_query {
                sink.report(view.span(header.at, header.end - 1), BRANCH_DIVERGENT_INNER_LOOP);
            }
        }
        if !self.headers.is_empty() && view.is_ident(i, "proceed") && view.punct(i + 1, b'(')
            && (view.tok(i).is_some_and(|tok| tok.after_dot())
                || (i >= 3 && view.colons(i - 2) && view.is_ident(i - 3, "RayQuery")))
        {
            for header in self.headers.iter_mut() {
                if i + 1 < header.end {
                    header.ray_query = true;
                }
            }
        }
        let Some(tok) = view.tok(i) else { return };
        if let Some(frame) = self.frames.last_mut()
            && i > frame.open
            && i >= frame.skip_to
        {
            if let Some(end) = nested_item_end(view, i) {
                frame.skip_to = end + 1;
            } else if !tok.in_attr() && !tok.after_dot() && !tok.after_colons() {
                match view.ident(i) {
                    Some("while") if !is_locally_allowed(view, i, "branch_divergent_inner_loop") => {
                        if let Some(end) = find_loop_body_open(view, i + 1).filter(|&open| open < frame.close) {
                            with alloc = sink.alloc {
                                self.headers.push(WhileHeader { at: i, end, ray_query: false });
                            }
                        }
                    }
                    Some("loop") if i + 1 < frame.close && view.punct(i + 1, b'{')
                        && !is_locally_allowed(view, i, "branch_divergent_inner_loop") =>
                    {
                        sink.report(view.span(i, i), BRANCH_DIVERGENT_INNER_LOOP);
                    }
                    _ => {}
                }
            }
        }
        if !tok.in_attr() && !tok.after_dot() && !tok.after_colons()
            && view.is_ident(i, "fn")
            && fn_has_gpu_attr(view, i, &["kernel", "fragment"])
            && let Some((_, _, open, close)) = find_fn_parts(view, i)
        {
            with alloc = sink.alloc {
                self.frames.push(Frame { open, close, skip_to: 0 });
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, found, message, none};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint};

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
        let msg = message(&only, src, &out, &out.list[0]);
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
