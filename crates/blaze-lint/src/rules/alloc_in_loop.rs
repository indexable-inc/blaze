#![blaze::spelling_table = "standard heap-allocating container names checked by the token-level alloc-in-loop lint"]
//! `alloc-in-loop` (`blaze::alloc_in_loop`): warns by default on fresh heap allocations directly
//! inside `for`/`while`/`loop` bodies (`Vec::new`, `String::new`, `HashMap::new`, `BTreeMap::new`,
//! `HashSet::new`, `BTreeSet::new`, `VecDeque::new`, `::with_capacity`, `format!`, `.to_string()`,
//! `.to_owned()`), suggesting hoisting the buffer outside the loop and `.clear()`ing or reusing a
//! per-turn scratch arena.
//!
//! Exempt in test code (`TestBits::ANY`) and locally suppressible with
//! `#[allow(blaze::alloc_in_loop)]` / `#[expect(blaze::alloc_in_loop)]` /
//! `#![allow(blaze::alloc_in_loop)]`.

use crate::engine::K;
use crate::rules::scope_track::{is_locally_allowed, matching_angle_close, path_start};
use crate::rules::{Kind, Module, Sink, View};
use crate::sequences::{W_FORMAT, W_NEW, W_TO_OWNED, W_TO_STRING, W_WITH_CAPACITY, WC_MOD_ALLOC_LOOP, WORD_CLASS};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::AllocInLoop,
    template: Template::AllocInLoop,
    name: "alloc-in-loop",
    lint: "alloc_in_loop",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[
        Kind {
            name: "alloc-ctor",
            message: "fresh heap allocation inside a loop allocates and frees every iteration: \
                      hoist the buffer outside the loop and `.clear()` it, or reuse a per-turn \
                      scratch arena (`#[allow(blaze::alloc_in_loop)]` to silence)",
        },
        Kind {
            name: "format-macro",
            message: "fresh heap allocation via `format!` inside a loop allocates every iteration: \
                      hoist a reusable `String` buffer outside the loop with `.clear()` + `write!`, \
                      or reuse a per-turn scratch arena (`#[allow(blaze::alloc_in_loop)]` to silence)",
        },
        Kind {
            name: "to-owned-alloc",
            message: "fresh heap allocation inside a loop allocates every iteration: borrow `&str`/`&[T]`, \
                      hoist a reusable buffer outside the loop and `.clear()` it, or reuse a per-turn \
                      scratch arena (`#[allow(blaze::alloc_in_loop)]` to silence)",
        },
    ],
    check,
};

const ALLOC_CTOR: u8 = 0;
const FORMAT_MACRO: u8 = 1;
const TO_OWNED_ALLOC: u8 = 2;

/// Fused single-pass entry point called from `Pass::on_word` on `WC_MOD_ALLOC_LOOP` when
/// `tok.in_loop() && !tok.in_attr()`.
#[inline]
pub(crate) fn check_at(view: &View<'_>, sink: &mut Sink<'_, '_>, i: usize, word_id: u16) {
    let Some(tok) = view.tok(i) else { return };
    if tok.after_dot() {
        if matches!(word_id, W_TO_STRING | W_TO_OWNED)
            && view.punct(i + 1, b'(')
            && view.punct(i + 2, b')')
            && !is_locally_allowed(view, i, "alloc_in_loop")
        {
            sink.report(view.span(i - 1, i + 2), TO_OWNED_ALLOC);
        }
    } else if !tok.is_decl_name() {
        if word_id == W_FORMAT {
            if view.punct(i + 1, b'!')
                && matches!(view.kind(i + 2), Some(K::P(b'(' | b'[' | b'{')))
                && !is_locally_allowed(view, i, "alloc_in_loop")
            {
                let start = path_start(view, i);
                sink.report(view.span(start, i + 1), FORMAT_MACRO);
            }
        } else if !matches!(word_id, W_TO_STRING | W_TO_OWNED)
            && let Some(end) = ctor_call_end(view, i)
            && !is_locally_allowed(view, i, "alloc_in_loop")
        {
            let start = path_start(view, i);
            sink.report(view.span(start, end), ALLOC_CTOR);
        }
    }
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
            if w != crate::sequences::NO_WORD && (WORD_CLASS[w as usize] & WC_MOD_ALLOC_LOOP) != 0 {
                check_at(view, sink, i, w);
            }
        }
        i += 1;
    }
}

/// If token `i` (`Vec`, `String`, `HashMap`, `BTreeMap`, ...) is followed by `::new(` /
/// `::with_capacity(` (or `::<...>::new(` / `::<...>::with_capacity(`), returns the token index of
/// `new`/`with_capacity`.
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
    if view.tok(method_idx).is_some_and(|t| matches!(t.word(), W_NEW | W_WITH_CAPACITY))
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

    const R: Rule = Rule::AllocInLoop;

    #[test]
    fn registration_metadata_and_steps() {
        assert!(R.name() == "alloc-in-loop");
        assert!(Rule::from_name("alloc-in-loop") == Some(R));
        assert!(R.lint() == Some("alloc_in_loop"));
        assert!(Rule::from_lint("alloc_in_loop") == Some(R));
        assert!(Template::AllocInLoop.rule() == R);
        assert!(!R.typed());
        assert!(crate::pgo::is_perf_rule(R));

        assert!(!Step::Rust.rules().runs(R));
        for step in [Step::Suggest, Step::Edition, Step::Strict] {
            assert!(step.rules().runs(R), "{} must run {}", step.name(), R.name());
            assert!(step.levels().of(R) == Level::Advice);
        }
        let allow = RootMarks::read("#![allow(blaze::alloc_in_loop)]\nfn f() {}");
        assert!(allow.levels(Step::Suggest.levels()).of(R) == Level::Off);
    }

    #[test]
    fn flags_heap_allocations_inside_all_loop_kinds() {
        assert!(
            found(R, "fn f(xs: &[u32]) { for _ in xs { let mut v = Vec::new(); v.push(1); } }", FILE)
                == [("alloc-ctor", "Vec::new")]
        );
        assert!(
            found(R, "fn f() { while cond() { let s = String::new(); use_s(&s); } }", FILE)
                == [("alloc-ctor", "String::new")]
        );
        assert!(
            found(R, "fn f() { loop { let m = HashMap::new(); break; } }", FILE)
                == [("alloc-ctor", "HashMap::new")]
        );
        assert!(
            found(R, "fn f(xs: &[u32]) { for _ in xs { let m = std::collections::BTreeMap::<u32, u32>::new(); } }", FILE)
                == [("alloc-ctor", "std::collections::BTreeMap::<u32, u32>::new")]
        );
        assert!(
            found(R, "fn f(xs: &[u32]) { for x in xs { let s = format!(\"{x}\"); } }", FILE)
                == [("format-macro", "format!")]
        );
        assert!(
            found(R, "fn f(xs: &[&str]) { for x in xs { let _ = x.to_string(); let _ = x.to_owned(); } }", FILE)
                == [("to-owned-alloc", ".to_string()"), ("to-owned-alloc", ".to_owned()")]
        );
        assert!(
            found(R, "fn f(xs: &[u32]) { for _ in xs { let _ = Vec::with_capacity(16); } }", FILE)
                == [("alloc-ctor", "Vec::with_capacity")]
        );

        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn f(xs: &[u32]) { for _ in xs { let _ = Vec::new(); } }";
        let only = RuleSet::only(&[R]);
        let mut out = Findings::new_in(alloc);
        assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
        let mut msg = OwnString::new_in(alloc);
        show_message(&only, src, &out, &out.list[0], &mut msg);
        assert!(msg.as_str().contains(".clear()"), "msg: {}", msg.as_str());
        assert!(msg.as_str().contains("scratch arena"), "msg: {}", msg.as_str());
        assert!(msg.as_str().contains("#[allow(blaze::alloc_in_loop)]"), "msg: {}", msg.as_str());
    }

    #[test]
    fn suppresses_with_allow_and_stays_silent_on_hoisted_scratch_and_non_loops() {
        none(
            R,
            &[
                // Hoisted buffer reused via `.clear()` inside the loop: zero warnings.
                "fn f(xs: &[u32]) { let mut buf = Vec::new(); let mut s = String::new(); for &x in xs { buf.clear(); s.clear(); buf.push(x); } }",
                // Explicit per-turn scratch arena via `new_in(scratch)` is not `::new()`.
                "fn f(xs: &[u32], scratch: Alloc<'_>) { for &x in xs { let mut v = Vec::new_in(scratch); v.push(x); } }",
                // Outside any loop.
                "fn f(x: &str) { let _ = Vec::new(); let _ = String::new(); let _ = HashMap::new(); let _ = BTreeMap::new(); let _ = format!(\"{x}\"); let _ = x.to_string(); let _ = x.to_owned(); }",
                // `for` iterator expression runs once before the loop.
                "fn f(x: &str) { for c in x.to_string().chars() { let _ = c; } }",
                // `impl Trait for Type`, `for<'a>`, `for const` are not runtime loops.
                "impl Foo for Bar { fn f() { let _ = Vec::new(); } }",
                "fn f<F: for<'a> Fn(&'a str)>() { let _ = String::new(); }",
                "fn f() { for const f in fields_of::<T>() { let _ = Vec::new(); } }",
                // Nested `fn` inside a loop resets loop depth (`whole == split`).
                "fn f(xs: &[u32]) { for _ in xs { fn helper() { let _ = Vec::new(); } helper(); } }",
                // Scoped allows (`#[allow]`, `#[expect]`, `#![allow]`).
                "#[allow(blaze::alloc_in_loop)]\nfn f(xs: &[u32]) { for _ in xs { let _ = Vec::new(); } }",
                "fn f(xs: &[u32]) { #[allow(blaze::alloc_in_loop)] for _ in xs { let _ = String::new(); } }",
                "fn f(xs: &[u32]) { for x in xs { #[expect(blaze::alloc_in_loop, reason = \"cold error\")] let _ = format!(\"{x}\"); } }",
                "#![allow(blaze::alloc_in_loop)]\nfn f(xs: &[u32]) { for _ in xs { let _ = HashMap::new(); } }",
                "fn f(xs: &[u32]) { #![allow(blaze::alloc_in_loop)] for _ in xs { let _ = BTreeMap::new(); } }",
                // Test code is exempt.
                "#[test]\nfn t() { for _ in 0..4 { let _ = Vec::new(); } }",
                "#[cfg(test)]\nmod tests { fn h() { for _ in 0..4 { let _ = format!(\"x\"); } } }",
            ],
        );

        // Statement-level allow suppresses only the annotated statement.
        let partial = "fn f(xs: &[&str]) { for x in xs { #[allow(blaze::alloc_in_loop)] let _ = x.to_string(); let _ = x.to_owned(); } }";
        assert!(found(R, partial, FILE) == [("to-owned-alloc", ".to_owned()")]);
        assert!(found(R, "fn f() { loop { let _ = Vec::new(); break; } }", Scope::file(TestBits::CFG, false, false)).is_empty());
    }
}
