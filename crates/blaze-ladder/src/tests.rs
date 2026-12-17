//! The front end (front2, through [`crate::run::build_new`]) on small programs: what it does
//! not take is a typed refusal naming the construct and its place, and a body that breaks a
//! bound is refused. The rungs themselves run in tests/ladder_front2.rs.

use std::alloc::Global;
use std::vec::Vec;

use crate::refusal::{NOT_YET, Refusal, RefusalRule, SourceFile, syntax_name};
use crate::run::{NewFront, OverflowChecks, build_new};

/// A package with no toolchain crate, its edition 2024, overflow checks on.
const NEW: NewFront<'static> = NewFront { package: "ladder", edition: "2024", shelf: None, overflow: OverflowChecks::On };

/// The refusals of the program of `files` (crate root `src/main.rs`): none when it builds, else
/// its build's error as findings ([`crate::run::RunError::refusals`]).
fn refusals(files: &[SourceFile<'_>]) -> Vec<Refusal, Global> {
    match build_new(files, "src/main.rs", NEW, blaze_own::testing::heap().shared().local()) {
        Ok(_) => Vec::new_in(Global),
        Err(error) => error.refusals(),
    }
}

/// A call whose bound no impl meets and a method no trait in scope has are refused, while the
/// same file with the impl builds (the control).
#[test]
fn an_unmet_bound_is_refused() {
    let head = "#![feature(no_core, lang_items)]\n#![no_core]\n#[lang = \"sized\"] trait Sized {}\n\
                trait Size { fn size(&self) -> usize; }\nstruct A { n: usize }\nstruct B { n: usize }\n\
                impl Size for A { fn size(&self) -> usize { self.n } }\n\
                fn of<T: Size>(t: &T) -> usize { t.size() }\n";
    let found = |main: &str| {
        let text = std::format!("{head}{main}");
        refusals(&[SourceFile { path: "src/main.rs", text: &text }])
    };
    let met = found("fn main() { let a = A { n: 1 }; let _x = of(&a); let _y = a.size(); }");
    assert!(met.is_empty(), "`A: Size` holds: {met:?}");
    assert!(!found("fn main() { let b = B { n: 1 }; let _x = of(&b); }").is_empty(), "`B: Size` has no impl");
    assert!(!found("fn main() { let b = B { n: 1 }; let _x = b.size(); }").is_empty(), "`B` has no method `size`");
}

/// A construct this build does not take is one refusal naming it, at its place, in the words
/// a Rust programmer uses, whichever stage refuses it: the construct here passes the front
/// end and the checker and is refused by the build. It is an or-pattern in a function parameter
/// (the Reference, "Function parameters": `PatternNoTopAlt`, so the or-pattern is parenthesized,
/// "Grouped patterns"; `fn f((E::A(x) | E::B(x)): E)` is irrefutable), which the build refuses
/// by name (blaze-build walk.rs, `bind_value`: "a pattern other than a binding, `_`, a tuple,
/// .."), at the or-pattern inside the parentheses. The plain rendering says it on its line and
/// closes with what this build runs today. Judge-changed 2026-11-16 (checks integrator, on the
/// coordinator's decision): was `a_closure_is_a_named_refusal`; the build now builds an unused
/// non-capturing closure, so a closure is no longer a refused construct. Judge-changed again
/// 2026-11-16 18:2x (run-path integrator B): was `an_underscore_assignment_is_a_named_refusal`;
/// blaze-build walk/discard.rs builds `_ = e` since the 17:22 snapshot, so it is no longer a
/// refused construct. Judge-changed 2026-11-27: `let (E::A(x) | E::B(x)) = e;` is now built by
/// blaze-build walk/matches/irrefutable.rs (`pat_has_or`), so the same irrefutable or-pattern
/// in a parameter (`bind_param`) exercises `bind_value`'s refusal.
#[test]
fn an_or_pattern_in_a_let_is_a_named_refusal() {
    let text = "enum E { A(u8), B(u8) }\nfn f((E::A(x) | E::B(x)): E) -> u8 { x }\nfn main() { let _ = f(E::A(1)); }";
    let files = [SourceFile { path: "src/main.rs", text }];
    let all = refusals(&files);
    assert_eq!(all.len(), 1, "{all:?}");
    let r = &all[0];
    assert_eq!(r.rule, RefusalRule::Unsupported, "{r:?}");
    assert!(r.construct.is_some_and(|c| c.starts_with("a pattern other than a binding, `_`,")), "{r:?}");
    assert!(r.message.ends_with(NOT_YET), "{}", r.message);
    let at = blaze_own::blaze_int::idx(r.place + r.start);
    // The or-pattern inside its grouping parentheses (line 2, column 7).
    assert!(text[at..].starts_with("E::A(x) | E::B(x))"), "{r:?}: at `{}`", &text[at..]);
    let column = at - crate::must_some(text.find('\n'), "two lines");
    let shown = crate::run::plain(&files, &all);
    let lines: Vec<&str> = shown.lines().collect();
    assert_eq!(lines.len(), 2, "{lines:?}");
    assert!(lines[0].starts_with(&std::format!("src/main.rs:2:{column}: ")) && lines[0].ends_with("is not supported by this build of blaze yet"), "{lines:?}");
    assert_eq!(lines[1], crate::run::RUNS_TODAY);
}

/// `where const { COND }` is evaluated at the impl's arguments, through a `const fn` over the
/// type: `true` lets `0u8.flat()` check; `false`, and a condition that calls a fn that is not
/// `const` (an evaluation error), leave the impl's method unfound: the probe drops the impl,
/// so the finding is `NoMethod` (it does not carry the condition's reason yet). Never true.
#[test]
fn a_where_const_condition_is_evaluated_at_the_impl_arguments() {
    for (value, body, holds) in [("true", "const fn", true), ("false", "const fn", false), ("true", "fn", false)] {
        let text = std::format!(
            "#![feature(no_core, lang_items, blaze_comptime)]\n#![no_core]\n#[lang = \"sized\"] trait Sized {{}}\n\
             {body} small<T>() -> bool {{ {value} }}\n\
             trait Flat {{ fn flat(&self) -> i32 {{ 42 }} }}\nimpl<T> Flat for T where const {{ small::<T>() }} {{}}\n\
             fn main() {{ let x = 0u8; let _ = x.flat(); }}"
        );
        let files = [SourceFile { path: "src/main.rs", text: &text }];
        let all = refusals(&files);
        if holds {
            assert!(all.is_empty(), "{value} {body}: {all:?}");
        } else {
            assert_eq!(all.len(), 1, "{value} {body}: {all:?}");
            assert!(all[0].message.contains("NoMethod"), "{value} {body}: {all:?}");
        }
    }
}

/// A `mod` with no file is one refusal of the program naming the module.
#[test]
fn a_missing_module_file_is_named() {
    let files = [SourceFile { path: "src/main.rs", text: "mod gone;\nfn main() {}" }];
    let all = refusals(&files);
    assert_eq!(all.len(), 1, "{all:?}");
    assert_eq!(all[0].rule, RefusalRule::Program, "{all:?}");
    assert!(all[0].message.contains("gone"), "{}", all[0].message);
}

/// Every node kind the parser makes has the words a Rust programmer uses for it, so no
/// refusal shows a parser's kind name.
#[test]
fn every_node_kind_has_a_plain_name() {
    use parser::SyntaxKind;
    let late = [
        SyntaxKind::UNSAFE_BINDER_CAST_EXPR,
        SyntaxKind::UNSAFE_BINDER_TYPE,
        SyntaxKind::SPEC_CLAUSE,
        SyntaxKind::UNION_TYPE,
        SyntaxKind::RECORD_TYPE,
        SyntaxKind::DO_EXPR,
        SyntaxKind::DEFER_EXPR,
        SyntaxKind::ERRDEFER_EXPR,
        SyntaxKind::IMPL_DELEGATE,
        SyntaxKind::USING_CLAUSE,
        SyntaxKind::USING_PARAM,
        SyntaxKind::WITH_EXPR,
        SyntaxKind::WITH_BINDING,
        SyntaxKind::REGION_STMT,
        SyntaxKind::IN_REGION_TYPE,
        SyntaxKind::EFFECT_ROW,
        SyntaxKind::REFINED_TYPE,
        SyntaxKind::MACHINE_DEF,
        SyntaxKind::MACHINE_STATE,
        SyntaxKind::MACHINE_TRANSITION,
    ];
    let nodes = (u16::from(SyntaxKind::ABI)..=u16::from(SyntaxKind::YIELD_EXPR)).map(SyntaxKind::from).chain(late);
    let missing: Vec<SyntaxKind> = nodes.filter(|&k| syntax_name(k).is_none()).collect();
    assert!(missing.is_empty(), "node kinds with no plain name: {missing:?}");
    for k in [SyntaxKind::TRY_EXPR, SyntaxKind::CLOSURE_EXPR, SyntaxKind::FOR_EXPR, SyntaxKind::MACRO_CALL, SyntaxKind::ENUM] {
        let words = crate::must_some(syntax_name(k), "named");
        assert!(!words.contains('_') || words.contains('`'), "{k:?}: {words}");
    }
    assert_eq!(syntax_name(SyntaxKind::TRY_EXPR), Some("the `?` operator"));
}
