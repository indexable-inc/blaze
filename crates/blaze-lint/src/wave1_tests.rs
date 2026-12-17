use blaze_lint_defs::{Level, LintId, LintSet, group};
use blaze_own::{DropWith, LinearGuard, cap::Vec};

use crate::wave1::Stream;
use crate::{
    ActiveLintMask, Findings, Rule, RuleSet, Scope, Scratch, Span, TestBits, Unit, Variants,
    Wave1Options, lint_with_wave1,
};

const FILE: Scope = Scope::file(TestBits::NONE, false, false);

fn check(name: &str, positive: &str, negative: &[&str]) {
    let Some(lint) = blaze_lint_defs::lint(name) else {
        panic!("unknown canonical lint {name}");
    };
    let id = lint.id();
    let active = ActiveLintMask::from_set(&LintSet::of(&[id]));
    assert!(!active.is_empty(), "{name}");
    let alloc = blaze_own::testing::heap().alloc();
    let mut syntax = LinearGuard::new(Vec::new(), |v| v.drop_with(alloc));
    let mut findings = Findings::new_in(alloc);
    for (text, expected) in core::iter::once((positive, 1))
        .chain(negative.iter().map(|&text| (text, 0)))
    {
        syntax.clear();
        let unit = Unit { text, holes: &[], scope: FILE };
        if let Err(error) = lint_with_wave1(
            &RuleSet::only(&[]), &unit, Wave1Options { active }, alloc, &mut findings, &mut syntax,
        ) {
            panic!("{name} on {text:?} failed: {error:?}");
        }
        assert_eq!(syntax.len(), expected, "{name} on {text:?}: {:?}", syntax.as_slice());
        for finding in &syntax[..] {
            assert_eq!(finding.lint, id);
            assert!(!finding.range.of(text).is_empty());
        }
    }
}

pub(super) struct Case {
    pub(super) name: &'static str,
    pub(super) positive: &'static str,
    pub(super) negative: &'static [&'static str],
}

pub(super) const fn case_lints<const N: usize>(cases: &[Case; N]) -> [LintId; N] {
    let mut ids = [LintId::WARNINGS; N];
    let mut i = 0;
    while i < N {
        ids[i] = LintId::named(cases[i].name);
        i += 1;
    }
    ids
}

const CASES: [Case; 38] = [
    Case {
        name: "while_true",
        positive: "fn f() { while true {} }",
        negative: &[
            "fn f() { while ready {} }",
            "m!(while true {});",
            "fn f() { while true && ready {} }",
        ],
    },
    Case {
        name: "double_negations",
        positive: "fn f(x: i32) { let a = --x; }",
        negative: &["fn f(x: i32) { let a = x - -x; }", "m!(--x);"],
    },
    Case {
        name: "redundant_semicolons",
        positive: "fn f() { work();; }",
        negative: &["fn f() { work(); }", "m!(;;);", "type A = [u8; 2];"],
    },
    Case {
        name: "unused_parens",
        positive: "fn f(x: bool) { if (x) {} }",
        negative: &[
            "fn f(x: bool) { if x {} }",
            "fn f() { let x = (1 + 2) * 3; }",
            "m!(if (x) {});",
        ],
    },
    Case {
        name: "unused_braces",
        positive: "fn f(y: u8) { let x = { y }; }",
        negative: &[
            "use foo::{self};",
            "use foo::{bar, baz};",
            "fn f() { let x = unsafe { y }; }",
            "fn f() { let x = { #[cfg(test)] y }; }",
            "m!(let x = { y };);",
        ],
    },
    Case {
        name: "non_snake_case",
        positive: "fn doWork() {}",
        negative: &["fn do_work() {}", "fn f() { let Some(x) = y; }"],
    },
    Case {
        name: "non_camel_case_types",
        positive: "struct byte_count;",
        negative: &[
            "struct ByteCount;",
            "fn f() { let byte_count = 0; }",
            "pub comptime fn schema() -> type using alloc: Alloc<'_> { u8 }",
            "comptime fn schema<T>() -> type where T: Copy { T }",
        ],
    },
    Case {
        name: "non_upper_case_globals",
        positive: "static mut byte_count: u8 = 0;",
        negative: &["const COUNT: u8 = 0;", "const fn byte_count() {}"],
    },
    Case {
        name: "clippy::almost_swapped",
        positive: "fn f(mut a: u8, mut b: u8) { a = b; b = a; }",
        negative: &[
            "fn f(mut a: u8, mut b: u8) { let t = a; a = b; b = t; }",
            "fn f() { a = b; c = a; }",
        ],
    },
    Case {
        name: "clippy::reversed_empty_ranges",
        positive: "fn f() { for x in 9..3 {} }",
        negative: &[
            "fn f() { for x in 3..9 {} }",
            "fn f() { for x in 3..=3 {} }",
            "fn f() { let x = 3..; }",
        ],
    },
    Case {
        name: "clippy::approx_constant",
        positive: "const X: f64 = 3.14159;",
        negative: &[
            "const X: f64 = 3.14;",
            "const X: f64 = core::f64::consts::PI;",
            "const X: f64 = 7.1234;",
        ],
    },
    Case {
        name: "clippy::zero_divided_by_zero",
        positive: "const X: f64 = 0.0 / 0.0;",
        negative: &["const X: f64 = 1.0 / 0.0;", "const X: f64 = f64::NAN;"],
    },
    Case {
        name: "clippy::bad_bit_mask",
        positive: "fn f(x: u8) { if (x & 3) == 4 {} }",
        negative: &["fn f(x: u8) { if (x & 3) == 1 {} }", "fn f() { let x = a && b; }"],
    },
    Case {
        name: "clippy::suspicious_assignment_formatting",
        positive: "fn f() { x =- y; }",
        negative: &["fn f() { x = -y; }", "fn f() { x -= y; }", "fn f() { x =-y; }"],
    },
    Case {
        name: "clippy::duplicate_underscore_argument",
        positive: "fn f(x: i32, y: i32, _x: i32) {}",
        negative: &["fn f(x: i32, _y: i32) {}"],
    },
    Case {
        name: "clippy::double_comparisons",
        positive: "fn f(a: i32, b: i32) { if a < b || a == b {} }",
        negative: &["fn f(a: i32, b: i32) { if a <= b {} }", "fn f() { if a < b || c == b {} }"],
    },
    Case {
        name: "clippy::ifs_same_cond",
        positive: "fn f() { if x { a(); } else if x { b(); } }",
        negative: &[
            "fn f() { if x { a(); } else if y { b(); } }",
            "fn f() { if x {} x = false; if x {} }",
        ],
    },
    Case {
        name: "clippy::mut_range_bound",
        positive: "fn f(mut end: u8) { for x in 0..end { work(); end -= 1; } }",
        negative: &[
            "fn f(end: u8) { for x in 0..end { other -= 1; } }",
            "fn f(end: u8) { for x in 0..end { let mut end = x; } }",
        ],
    },
    Case {
        name: "clippy::needless_bool",
        positive: "fn f(x: bool) -> bool { if x { true } else { false } }",
        negative: &["fn f(x: bool) -> bool { x }", "fn f() { if x { true } else { y } }"],
    },
    Case {
        name: "clippy::identity_op",
        positive: "fn f(x: u8) -> u8 { x + 0 }",
        negative: &["fn f(x: u8) -> u8 { x + 1 }", "fn f(x: u8) -> u8 { x + 0 * y }"],
    },
    Case {
        name: "clippy::redundant_closure_call",
        positive: "fn f() { (|| 1)(); }",
        negative: &["fn f() { let f = || 1; use_fn(f); }", "fn f() { (a || b)(); }"],
    },
    Case {
        name: "clippy::needless_else",
        positive: "fn f() { if x {} else {} }",
        negative: &["fn f() { if x {} }", "fn f() { if x {} else { work(); } }"],
    },
    Case {
        name: "clippy::needless_return",
        positive: "fn f() -> u8 { return 1; }",
        negative: &["fn f() -> u8 { 1 }", "fn f() -> u8 { if x { return 1; } 2 }"],
    },
    Case {
        name: "clippy::collapsible_if",
        positive: "fn f() { if x { if y { work(); } } }",
        negative: &["fn f() { if x && y { work(); } }", "fn f() { if x { if y {} } else {} }"],
    },
    Case {
        name: "clippy::collapsible_else_if",
        positive: "fn f() { if x {} else { if y { work(); } } }",
        negative: &[
            "fn f() { if x {} else if y { work(); } }",
            "fn f() { if x {} else { if y {} work(); } }",
        ],
    },
    Case {
        name: "clippy::redundant_field_names",
        positive: "fn f(x: u8) { let s = S { x: x }; }",
        negative: &["fn f(x: u8) { let s = S { x }; }", "fn f() { let s = S { x: y }; }"],
    },
    Case {
        name: "clippy::unneeded_field_pattern",
        positive: "fn f() { let S { x: _, .. } = s; }",
        negative: &["fn f() { let S { x, .. } = s; }", "fn f() { let S { x: y, .. } = s; }"],
    },
    Case {
        name: "clippy::let_and_return",
        positive: "fn f() -> u8 { let x = 1; x }",
        negative: &["fn f() -> u8 { let x = 1; x + 1 }", "fn f() { let x = 1; x; }"],
    },
    Case {
        name: "clippy::manual_range_contains",
        positive: "fn f(x: i32) -> bool { x >= 2 && x < 9 }",
        negative: &[
            "fn f(x: i32) -> bool { (2..9).contains(&x) }",
            "fn f() { if x >= 2 && y < 9 {} }",
        ],
    },
    Case {
        name: "clippy::manual_is_ascii_check",
        positive: "fn f(x: char) -> bool { x >= 'a' && x <= 'z' }",
        negative: &[
            "fn f(x: char) -> bool { x.is_ascii_lowercase() }",
            "fn f() { if x >= 'b' && x <= 'z' {} }",
        ],
    },
    Case {
        name: "clippy::vec_init_then_push",
        positive: "fn f() { let mut v = Vec::new(); v.push(1); }",
        negative: &[
            "fn f() { let v = vec![1]; }",
            "fn f() { let mut v = Vec::new(); other.push(1); }",
            "use blaze_own::cap::Vec; fn f() using alloc: Alloc<'_> { let mut v = Vec::new(); v.push(1); }",
            "fn f() using alloc: Alloc<'_> { use bstd::cap::*; let mut v = Vec::new(); v.push(1); }",
        ],
    },
    Case {
        name: "clippy::to_string_in_format_args",
        positive: "fn f(x: u8) { println!(\"{}\", x.to_string()); }",
        negative: &[
            "fn f(x: u8) { println!(\"{}\", x); }",
            "fn f() { custom!(\"{}\", x.to_string()); }",
            "fn f() { println!(\"{:?}\", x.to_string()); }",
        ],
    },
    Case {
        name: "clippy::redundant_pub_crate",
        positive: "mod hidden { pub(crate) fn f() {} }",
        negative: &["pub mod visible { pub(crate) fn f() {} }", "pub(crate) fn f() {}"],
    },
    Case {
        name: "clippy::branches_sharing_code",
        positive: "fn f() { if x { start(); a(); } else { start(); b(); } }",
        negative: &[
            "fn f() { start(); if x { a(); } else { b(); } }",
            "fn f() { if x { a(); } else { b(); } }",
        ],
    },
    Case {
        name: "clippy::debug_assert_with_mut_call",
        positive: "fn f() { debug_assert!(change(&mut x)); }",
        negative: &["fn f() { assert!(change(&mut x)); }", "fn f() { debug_assert!(check(&x)); }"],
    },
    Case {
        name: "clippy::cognitive_complexity",
        positive: concat!("fn f() {",
            "if x {} if x {} if x {} if x {} if x {} if x {} if x {} if x {} if x {}",
            "if x {} if x {} if x {} if x {} if x {} if x {} if x {} if x {} if x {}",
            "if x {} if x {} if x {} if x {} if x {} if x {} if x {} if x {} }"),
        negative: &["fn f() { if x {} }", "m!(if x {});"],
    },
    Case {
        name: "clippy::excessive_precision",
        positive: "const X: f32 = 1.234567890123f32;",
        negative: &[
            "const X: f32 = 1.234f32;",
            "const X: f64 = 1.234567890123f64;",
            "const X: f32 = 3.4028235678e38f32;",
        ],
    },
    Case {
        name: "clippy::use_self",
        positive: "impl Widget { fn new() -> Widget { Self {} } }",
        negative: &[
            "impl Widget { fn new() -> Self { Self {} } }",
            "impl Widget { fn new() -> Other { Other {} } }",
        ],
    },
];

const CASE_LINTS: &[LintId] = &case_lints(&CASES);

#[test]
fn all_cases() {
    for case in &CASES {
        check(case.name, case.positive, case.negative);
    }
}

#[test]
fn cognitive_complexity_tracks_the_body_after_using_and_both_match_forms() {
    // Each nested if scores two. The match itself brings the total to 27.
    for positive in [
        concat!("fn f<T>(x: T) -> () using alloc: Alloc<'_> { x.match { _ => {",
            "if a {} if a {} if a {} if a {} if a {} if a {} if a {}",
            "if a {} if a {} if a {} if a {} if a {} if a {} } } }"),
        concat!("fn f(x: bool) { x |> match { _ => {",
            "if a {} if a {} if a {} if a {} if a {} if a {} if a {}",
            "if a {} if a {} if a {} if a {} if a {} if a {} } } }"),
        concat!("fn f(x: bool) { x.match { _ => {",
            "if a {} if a {} if a {} if a {} if a {} if a {} if a {}",
            "fn local<T>() using alloc: Alloc<'_> { if b {} } fn empty() {}",
            "if a {} if a {} if a {} if a {} if a {} if a {} } } }"),
    ] {
        check("clippy::cognitive_complexity", positive, &[
            concat!("fn f(x: bool) { x.match { _ => {} }",
                "if a {} if a {} if a {} if a {} if a {} if a {} if a {}",
                "if a {} if a {} if a {} if a {} if a {} if a {} }"),
            concat!("fn f(x: bool) { x.match { _ => {",
                "if a {} if a {} if a {} if a {} if a {} if a {}",
                "fn local<T>() { if b {} }",
                "if a {} if a {} if a {} if a {} if a {} if a {} } } }"),
        ]);
    }
}

#[test]
fn both_waves_walk_deep_matches_and_attributes_once() -> Result<(), crate::LintError> {
    use core::fmt::Write;

    let mut source = blaze_own::FixedString::<16384>::new();
    assert!(source.write_str("#[a").is_ok());
    for _ in 0..512 {
        assert!(source.write_str("(").is_ok());
    }
    for _ in 0..512 {
        assert!(source.write_str(")").is_ok());
    }
    assert!(source.write_str("] fn f(x: bool) { ").is_ok());
    for _ in 0..512 {
        assert!(source.write_str("x.match{_=>x |> match{_=>").is_ok());
    }
    assert!(source.write_str("x").is_ok());
    for _ in 0..512 {
        assert!(source.write_str("}}").is_ok());
    }
    assert!(source.write_str("}").is_ok());

    let alloc = blaze_own::testing::heap().alloc();
    let mut scratch = Scratch::new_in(alloc);
    let mut findings = Findings::new_in(alloc);
    let mut syntax = LinearGuard::new(Vec::new(), |v| v.drop_with(alloc));
    let unit = Unit { text: source.as_str(), holes: &[], scope: FILE.in_blaze_edition() };
    let variants = Variants::new_in(alloc);
    let mut stream = Stream::new(ActiveLintMask::ALL, true, &mut syntax, alloc);
    let done = crate::lint_in_scratch_with_wave1(
        &RuleSet::only(&[]), &unit, &variants, 0, &mut scratch, &mut findings, &mut stream,
    )?;
    assert_eq!(done.walk_visits, crate::index(done.tokens));
    drop(stream);
    let cognitive = LintId::named("clippy::cognitive_complexity");
    assert_eq!(syntax.iter().filter(|f| f.lint == cognitive).count(), 1);
    Ok(())
}

#[test]
fn precision_includes_values_that_round_down_to_f32_max() {
    check("clippy::excessive_precision", "const X: f32 = 3.4028235677e38f32;", &[]);
}

#[test]
fn all_lints_share_the_walk() -> Result<(), crate::LintError> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut scratch = Scratch::new_in(alloc);
    let mut findings = Findings::new_in(alloc);
    let mut syntax = LinearGuard::new(Vec::new(), |v| v.drop_with(alloc));
    let text = "fn Child() {} fn demo() { while true { todo!(); } println!(\"{}\", x.to_string()); }";
    let holes = [Span::new(0, crate::count("fn Child() {}".len())?)];
    let unit = Unit { text, holes: &holes, scope: FILE };
    let variants = Variants::new_in(alloc);
    let mut stream = Stream::new(ActiveLintMask::ALL, true, &mut syntax, alloc);
    let done = crate::lint_in_scratch_with_wave1(
        &RuleSet::ALL, &unit, &variants, 0, &mut scratch, &mut findings, &mut stream,
    )?;
    assert!(done.tokens > 0);
    assert_eq!(done.walk_visits, crate::index(done.tokens) + holes.len());
    assert!(stream.handlers > 0);
    drop(stream);
    assert_eq!(syntax.len(), 2);
    assert_eq!(syntax[0].lint, LintId::named("while_true"));
    assert_eq!(syntax[1].lint, LintId::named("clippy::to_string_in_format_args"));
    assert!(findings.list.iter().any(|f| f.template.rule() == Rule::LeftUndone));
    Ok(())
}

#[test]
fn empty_mask_runs_no_handlers() -> Result<(), crate::LintError> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut scratch = Scratch::new_in(alloc);
    let mut findings = Findings::new_in(alloc);
    let mut syntax = LinearGuard::new(Vec::new(), |v| v.drop_with(alloc));
    let unit = Unit { text: "fn F() { while true { todo!(); } }", holes: &[], scope: FILE };
    let variants = Variants::new_in(alloc);
    let mut stream = Stream::new(ActiveLintMask::EMPTY, true, &mut syntax, alloc);
    let done = crate::lint_in_scratch_with_wave1(
        &RuleSet::ALL, &unit, &variants, 0, &mut scratch, &mut findings, &mut stream,
    )?;
    assert_eq!(done.walk_visits, crate::index(done.tokens));
    assert!(done.tokens > 0);
    assert_eq!(stream.handlers, 0);
    drop(stream);
    assert!(syntax.is_empty());
    assert!(findings.list.iter().any(|f| f.template.rule() == Rule::LeftUndone));
    Ok(())
}

#[test]
fn activation_uses_registry_levels() {
    let supported = ActiveLintMask::LINTS;
    assert_eq!(CASE_LINTS.len(), 38);
    assert!(CASE_LINTS.iter().all(|&id| supported.contains(id)));
    assert_eq!(CASE_LINTS.iter().filter(|id| id.lint().name.starts_with("clippy::")).count(), 30);
    assert_eq!(supported.iter().count(), CASE_LINTS.len() + crate::wave2::IDS.len());
    assert_eq!(ActiveLintMask::from_set(&supported), ActiveLintMask::ALL);
    let mut enabled = LintSet::EMPTY;
    for (name, level) in [
        ("clippy::correctness", Level::Deny),
        ("clippy::suspicious", Level::Warn),
        ("clippy::complexity", Level::Warn),
        ("clippy::perf", Level::Warn),
        ("clippy::style", Level::Warn),
        ("clippy::nursery", Level::Allow),
        ("clippy::pedantic", Level::Allow),
        ("clippy::restriction", Level::Allow),
        ("clippy::cargo", Level::Allow),
    ] {
        let Some(group) = group(name) else {
            panic!("unknown lint group {name}");
        };
        for lint in group.lints {
            assert_eq!(lint.default_level, level, "{}", lint.name);
            if level != Level::Allow {
                enabled.insert(lint.id());
            }
        }
    }
    for id in supported.iter() {
        if CASE_LINTS.contains(&id) && !id.lint().name.starts_with("clippy::") {
            assert_eq!(id.lint().default_level, Level::Warn);
        }
        if !id.lint().name.starts_with("clippy::") && id.lint().default_level != Level::Allow {
            enabled.insert(id);
        }
    }
    assert_eq!(ActiveLintMask::upstream_defaults(), ActiveLintMask::from_set(&enabled));
    assert_eq!(Wave1Options::default().active, ActiveLintMask::EMPTY);
    assert!(ActiveLintMask::from_levels(|_| Level::Allow).is_empty());
    assert_eq!(ActiveLintMask::from_levels(|_| Level::Expect), ActiveLintMask::ALL);
}
