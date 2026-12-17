//! `clone-in-loop` (`blaze::clone_in_loop`): warns by default on `.clone()` / `Clone::clone(..)`
//! inside `for`/`while`/`loop` bodies, suggesting borrowing `&T`, `Copy` handles/IDs, or `bstd::cap::Soa<C>`.
//!
//! Exempt in test code (`TestBits::ANY`) and locally suppressible with
//! `#[allow(blaze::clone_in_loop)]` / `#[expect(blaze::clone_in_loop)]` /
//! `#![allow(blaze::clone_in_loop)]`.

use crate::loop_tokens::terminal_target;
use crate::rules::scope_track::{is_locally_allowed, path_start, piped_path};
use crate::rules::{Kind, Module, Sink, View};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::CloneInLoop,
    template: Template::CloneInLoop,
    name: "clone-in-loop",
    lint: "clone_in_loop",
    version: 3,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "clone-in-loop",
        message: "`.clone()` inside a loop can copy heap data or contend on refcounts every \
                  iteration: prefer borrowing `&T`, `Copy` handles/IDs, or `bstd::cap::Soa<C>`",
    }],
};

const CLONE_IN_LOOP: u8 = 0;

/// Fused single-pass entry point called from `Pass::on_word` on `W_CLONE` when
/// `tok.in_loop() && !tok.in_attr()`.
#[inline]
pub(crate) fn check_at(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize) {
    let Some(tok) = view.tok(i) else { return };
    if tok.after_dot() && view.punct(i + 1, b'(') && view.punct(i + 2, b')') {
        if !is_locally_allowed(view, i, "clone_in_loop") {
            sink.report(view.span(i - 1, i + 2), CLONE_IN_LOOP);
        }
    } else if view.after_pipe(i) && terminal_target(view, i) {
        if !is_locally_allowed(view, i, "clone_in_loop") {
            sink.report(view.span(i, i), CLONE_IN_LOOP);
        }
    } else if tok.after_colons()
        && i >= 3
        && view.is_ident(i - 3, "Clone")
        && (view.punct(i + 1, b'(') || (terminal_target(view, i) && piped_path(view, i - 3)))
        && !is_locally_allowed(view, i, "clone_in_loop")
    {
        let start = path_start(view, i - 3);
        sink.report(view.span(start, i), CLONE_IN_LOOP);
    }
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, found, message, none};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint};

    const R: Rule = Rule::CloneInLoop;

    #[test]
    fn registration_metadata_and_steps() {
        assert!(R.name() == "clone-in-loop");
        assert!(Rule::from_name("clone-in-loop") == Some(R));
        assert!(R.lint() == Some("clone_in_loop"));
        assert!(Rule::from_lint("clone_in_loop") == Some(R));
        assert!(Template::CloneInLoop.rule() == R);
        assert!(!R.typed());
        assert!(crate::pgo::is_perf_rule(R));

        assert!(!Step::Rust.rules().runs(R));
        for step in [Step::Suggest, Step::Edition, Step::Strict] {
            assert!(step.rules().runs(R), "{} must run {}", step.name(), R.name());
            assert!(step.levels().of(R) == Level::Advice);
        }
        let allow = RootMarks::read("#![allow(blaze::clone_in_loop)]\nfn f() {}");
        assert!(allow.levels(Step::Suggest.levels()).of(R) == Level::Off);
    }

    #[test]
    fn piped_clones_require_a_runtime_loop_and_a_complete_target() {
        let text = "fn f() { loop { x |> clone |> consume; x |> core::clone::Clone::clone;
            comptime { x.clone(); } x |> clone::other; x |> clone!(); let f = Clone::clone; } }";
        assert_eq!(found(R, text, FILE), [
            ("clone-in-loop", "clone"), ("clone-in-loop", "core::clone::Clone::clone")
        ]);
        none(R, &[
            "pub comptime fn f() -> type { loop { x |> clone; x.clone(); } }",
            "fn f() { inline for x in fields { x |> clone; } }",
            "fn f() { loop { x | > clone; } }",
        ]);
    }

    #[test]
    fn flags_clone_inside_all_loop_kinds() {
        assert!(
            found(R, "fn f(xs: &[String]) { for x in xs { let _ = x.clone(); } }", FILE)
                == [("clone-in-loop", ".clone()")]
        );
        assert!(
            found(R, "fn f(s: &String) { while cond() { let _ = s.clone(); } }", FILE)
                == [("clone-in-loop", ".clone()")]
        );
        assert!(
            found(R, "fn f(s: &String) { loop { let _ = Clone::clone(s); break; } }", FILE)
                == [("clone-in-loop", "Clone::clone")]
        );
        assert!(
            found(R, "fn f(s: &String) { for _ in 0..4 { let _ = core::clone::Clone::clone(s); } }", FILE)
                == [("clone-in-loop", "core::clone::Clone::clone")]
        );

        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn f(xs: &[String]) { for x in xs { let _ = x.clone(); } }";
        let only = RuleSet::only(&[R]);
        let mut out = Findings::new_in(alloc);
        assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
        let msg = message(&only, src, &out, &out.list[0]);
        assert!(msg.as_str().contains("borrowing `&T`"), "msg: {}", msg.as_str());
        assert!(msg.as_str().contains("bstd::cap::Soa<C>"), "msg: {}", msg.as_str());
    }

    #[test]
    fn suppresses_with_allow_and_stays_silent_outside_loops_and_in_tests() {
        none(
            R,
            &[
                // Outside any loop: zero warnings.
                "fn f(s: &String) { let _ = s.clone(); let _ = Clone::clone(s); }",
                // Borrowing `&T` or `Copy` handles/IDs inside loops: zero warnings.
                "fn f(xs: &[String], ids: &[EntityId]) { for x in xs { use_str(x.as_str()); } for &id in ids { use_id(id); } }",
                // `for` iterator expression runs once before the loop.
                "fn f(xs: &Vec<u32>) { for x in xs.clone() { let _ = x; } }",
                "fn unroll() { inline for f in fields { let _ = f.clone(); } }",
                // `impl Trait for Type`, `for<'a>`, `for const` are not runtime loops.
                "impl Clone for Foo { fn clone(&self) -> Self { Self { a: self.a.clone() } } }",
                "fn f<F: for<'a> Fn(&'a str)>(s: &String) { let _ = s.clone(); }",
                "fn f(s: &String) { for const f in fields_of::<T>() { let _ = s.clone(); } }",
                // Nested `fn` inside a loop resets loop depth (`whole == split`).
                "fn f(xs: &[String]) { for _ in xs { fn helper(s: &String) { let _ = s.clone(); } helper(&xs[0]); } }",
                // Scoped allows (`#[allow]`, `#[expect]`, `#![allow]`).
                "#[allow(blaze::clone_in_loop)]\nfn f(xs: &[String]) { for x in xs { let _ = x.clone(); } }",
                "fn f(xs: &[String]) { #[allow(blaze::clone_in_loop)] for x in xs { let _ = x.clone(); } }",
                "fn f(xs: &[String]) { for x in xs { #[expect(blaze::clone_in_loop, reason = \"owned sink\")] let _ = x.clone(); } }",
                "#![allow(blaze::clone_in_loop)]\nfn f(xs: &[String]) { for x in xs { let _ = x.clone(); } }",
                "fn f(xs: &[String]) { #![allow(blaze::clone_in_loop)] for x in xs { let _ = x.clone(); } }",
                // Test code is exempt.
                "#[test]\nfn t() { let s = String::new(); for _ in 0..4 { let _ = s.clone(); } }",
                "#[cfg(test)]\nmod tests { fn h(s: &String) { for _ in 0..4 { let _ = s.clone(); } } }",
            ],
        );

        // Statement-level allow suppresses only the annotated statement.
        let partial = "fn f(xs: &[String]) { for x in xs { #[allow(blaze::clone_in_loop)] let _ = x.clone(); let _ = Clone::clone(x); } }";
        assert!(found(R, partial, FILE) == [("clone-in-loop", "Clone::clone")]);
        assert!(found(R, "fn f(s: &String) { loop { let _ = s.clone(); break; } }", Scope::file(TestBits::CFG, false, false)).is_empty());
    }
}
