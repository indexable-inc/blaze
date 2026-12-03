//! `compile-in-loop` (`blaze::compile_in_loop`): warns by default on pattern/automaton
//! compilation (`Pattern::new`, `Pattern::new_in`, `Regex::new`, `RegexSet::new`, `Glob::new`,
//! `Finder::new`, `AhoCorasick::new`) inside `for`/`while`/`loop` bodies, recommending hoisting
//! compilation outside the loop (or into a compile-time `bstd::automaton` DFA).
//!
//! Dispatched directly from `Pass::on_word` on `WC_MOD_COMPILE_PAT` when `tok.in_loop()`
//! (`saw_in_loop & SAW_COMPILE_PAT`), paying 0 ns on units without pattern compilation in loops.
//!
//! Exempt in test code (`TestBits::ANY`) and locally suppressible with
//! `#[allow(blaze::compile_in_loop)]` / `#[expect(blaze::compile_in_loop)]` /
//! `#![allow(blaze::compile_in_loop)]`.

use crate::rules::scope_track::{is_locally_allowed, matching_angle_close, path_start};
use crate::rules::{Kind, Module, Sink, View};
use crate::sequences::{W_NEW, W_NEW_IN, WC_MOD_COMPILE_PAT, WORD_CLASS};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::CompileInLoop,
    template: Template::CompileInLoop,
    name: "compile-in-loop",
    lint: "compile_in_loop",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "compile-in-loop",
        message: "compiling a pattern/automaton inside a loop rebuilds the state machine every \
                  iteration: hoist pattern compilation outside the loop (or use a compile-time \
                  `bstd::automaton` DFA; `#[allow(blaze::compile_in_loop)]` to silence)",
    }],
    check,
};

const COMPILE_IN_LOOP: u8 = 0;

/// Fused single-pass entry point called from `Pass::on_word` on `WC_MOD_COMPILE_PAT` when
/// `tok.in_loop() && !tok.in_attr()`.
#[inline]
pub(crate) fn check_at(view: &View<'_>, sink: &mut Sink<'_, '_>, i: usize) {
    let Some(tok) = view.tok(i) else { return };
    if tok.after_dot() || tok.is_decl_name() {
        return;
    }
    let Some(method_idx) = ctor_call_end(view, i) else {
        return;
    };
    if is_locally_allowed(view, i, "compile_in_loop") {
        return;
    }
    let start = path_start(view, i);
    sink.report(view.span(start, method_idx), COMPILE_IN_LOOP);
}

pub(crate) fn check(view: &View<'_>, sink: &mut Sink<'_, '_>) {
    let len = view.len();
    let mut i = 0;
    // Bounded: one turn per token.
    while i < len {
        if let Some(tok) = view.tok(i)
            && tok.in_loop()
            && !tok.in_attr()
        {
            let w = tok.word();
            if w != crate::sequences::NO_WORD && (WORD_CLASS[w as usize] & WC_MOD_COMPILE_PAT) != 0 {
                check_at(view, sink, i);
            }
        }
        i += 1;
    }
}

/// If token `i` (`Pattern`, `Regex`, `RegexSet`, `Glob`, `Finder`, `AhoCorasick`) is followed by
/// `::new(` or `::new_in(` (with optional turbofish `::<...>::new(` / `::new_in(`), returns the
/// token index of `new`/`new_in`.
fn ctor_call_end(view: &View<'_>, i: usize) -> Option<usize> {
    if !view.colons(i + 1) {
        return None;
    }
    let method_idx = if view.punct(i + 3, b'<') {
        let gt = matching_angle_close(view, i + 3)?;
        if !view.colons(gt + 1) {
            return None;
        }
        gt + 3
    } else {
        i + 3
    };
    if view.tok(method_idx).is_some_and(|t| matches!(t.word(), W_NEW | W_NEW_IN))
        && view.punct(method_idx + 1, b'(')
    {
        Some(method_idx)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::String as OwnString;

    use crate::rules::tests::{FILE, found, none};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint, show_message};

    const R: Rule = Rule::CompileInLoop;

    #[test]
    fn registration_metadata_and_steps() {
        assert!(R.name() == "compile-in-loop");
        assert!(Rule::from_name("compile-in-loop") == Some(R));
        assert!(R.lint() == Some("compile_in_loop"));
        assert!(Rule::from_lint("compile_in_loop") == Some(R));
        assert!(Template::CompileInLoop.rule() == R);
        assert!(!R.typed());
        assert!(crate::pgo::is_perf_rule(R));

        assert!(!Step::Rust.rules().runs(R));
        for step in [Step::Suggest, Step::Edition, Step::Strict] {
            assert!(step.rules().runs(R), "{} must run {}", step.name(), R.name());
            assert!(step.levels().of(R) == Level::Advice);
        }
        let allow = RootMarks::read("#![allow(blaze::compile_in_loop)]\nfn f() {}");
        assert!(allow.levels(Step::Suggest.levels()).of(R) == Level::Off);
    }

    #[test]
    fn flags_pattern_compilation_inside_all_loop_kinds() {
        assert!(
            found(R, "fn f(xs: &[&str]) { for s in xs { let p = Pattern::new(\"foo*\"); let _ = p.matches(s); } }", FILE)
                == [("compile-in-loop", "Pattern::new")]
        );
        assert!(
            found(R, "fn f(xs: &[&str], a: Alloc<'_>) { for s in xs { let _ = bstd::pat::Pattern::new_in(\"a*\", a); } }", FILE)
                == [("compile-in-loop", "bstd::pat::Pattern::new_in")]
        );
        assert!(
            found(R, "fn f(xs: &[&str]) { while next() { let _ = regex::Regex::new(\"[a-z]+\"); } }", FILE)
                == [("compile-in-loop", "regex::Regex::new")]
        );
        assert!(
            found(R, "fn f() { loop { let _ = RegexSet::new([\"a\", \"b\"]); break; } }", FILE)
                == [("compile-in-loop", "RegexSet::new")]
        );
        assert!(
            found(R, "fn f(xs: &[&str]) { for _ in xs { let _ = Glob::new(\"*.rs\"); } }", FILE)
                == [("compile-in-loop", "Glob::new")]
        );
        assert!(
            found(R, "fn f(xs: &[&[u8]]) { for b in xs { let _ = memmem::Finder::new(b\"needle\").find(b); } }", FILE)
                == [("compile-in-loop", "memmem::Finder::new")]
        );
        assert!(
            found(R, "fn f(xs: &[&str]) { for _ in xs { let _ = AhoCorasick::new([\"foo\", \"bar\"]); } }", FILE)
                == [("compile-in-loop", "AhoCorasick::new")]
        );

        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn f(xs: &[&str]) { for _ in xs { let _ = Regex::new(\"[0-9]+\"); } }";
        let only = RuleSet::only(&[R]);
        let mut out = Findings::new_in(alloc);
        assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
        assert!(out.list.len() == 1);
        let mut msg = OwnString::new_in(alloc);
        show_message(&only, src, &out, &out.list[0], &mut msg);
        assert!(msg.as_str().contains("hoist"), "msg: {}", msg.as_str());
        assert!(msg.as_str().contains("#[allow(blaze::compile_in_loop)]"), "msg: {}", msg.as_str());
    }

    #[test]
    fn suppresses_with_allow_and_stays_silent_when_hoisted_or_in_tests() {
        none(
            R,
            &[
                // Hoisted outside the loop: zero warnings!
                "fn f(xs: &[&str]) { let re = Regex::new(\"[0-9]+\").unwrap(); let f = Finder::new(b\"x\"); for s in xs { let _ = re.is_match(s); let _ = f.find(s.as_bytes()); } }",
                // Outside any loop.
                "fn f() { let _ = Pattern::new(\"*\"); let _ = RegexSet::new([\"a\"]); let _ = Glob::new(\"*.rs\"); let _ = AhoCorasick::new([\"a\"]); }",
                // `for` iterator expression runs once before the loop body.
                "fn f(s: &str) { for m in Regex::new(\"a\").unwrap().find_iter(s) { let _ = m; } }",
                // `impl Trait for Type`, `for<'a>`, `for const` are not runtime loops.
                "impl Foo for Bar { fn f() { let _ = Regex::new(\"a\"); } }",
                "fn f<F: for<'a> Fn(&'a str)>() { let _ = Glob::new(\"*.rs\"); }",
                "fn f() { for const f in fields_of::<T>() { let _ = Finder::new(b\"x\"); } }",
                // Nested `fn` inside a loop resets loop depth (`whole == split`).
                "fn f(xs: &[&str]) { for _ in xs { fn helper() { let _ = Regex::new(\"a\"); } helper(); } }",
                // Comments and string literals never trigger.
                "fn f(xs: &[&str]) { for _ in xs { let _ = \"Regex::new(x) Pattern::new(y)\"; } }",
                // Scoped allows.
                "#[allow(blaze::compile_in_loop)]\nfn f(xs: &[&str]) { for _ in xs { let _ = Regex::new(\"a\"); } }",
                "fn f(xs: &[&str]) { #[allow(blaze::compile_in_loop)] for _ in xs { let _ = Pattern::new(\"a\"); } }",
                "fn f(xs: &[&str]) { for _ in xs { #[expect(blaze::compile_in_loop, reason = \"dynamic per-item pattern\")] let _ = Glob::new(\"a\"); } }",
                "#![allow(blaze::compile_in_loop)]\nfn f(xs: &[&str]) { for _ in xs { let _ = Finder::new(b\"a\"); } }",
                // Test code is exempt.
                "#[test]\nfn t() { for _ in 0..3 { let _ = Regex::new(\"a\"); } }",
                "#[cfg(test)]\nmod tests { fn h() { for _ in 0..3 { let _ = Pattern::new(\"a\"); } } }",
            ],
        );

        let partial = "fn f(xs: &[&str]) { for _ in xs { #[allow(blaze::compile_in_loop)] let _ = Regex::new(\"a\"); let _ = Glob::new(\"b\"); } }";
        assert!(found(R, partial, FILE) == [("compile-in-loop", "Glob::new")]);
        assert!(found(R, "fn f() { loop { let _ = Regex::new(\"a\"); break; } }", Scope::file(TestBits::CFG, false, false)).is_empty());
    }
}
