//! Unified syntax through the edition manifest, name resolution, front2 and checked records.

use super::assertions::{must_ok, must_some};
use super::check::{check, check_borrows, with_names};
use blaze_ladder::front2::keys::checker_of;
use blaze_ladder::front2::project::{BodyRef, ProjectWorld};
use blaze_ladder::front2::reads::FactKind;
use blaze_ladder::refusal::SourceFile;
use blaze_typeck::{AdjustKind, DiagCode, ExprId, PatId, UnionPat, checked_record};
use edition::BlazeEdition;

const BLAZE: &str = BlazeEdition::Blaze2026_11.manifest();
const HEAD: &str = r#"#![feature(no_core, lang_items)]
#![no_core]
#![no_main]
#[lang = "sized"] trait Sized {}
#[lang = "copy"] trait Copy {}
impl Copy for i32 {}
impl Copy for bool {}
impl Copy for u8 {}
impl Copy for u16 {}
impl Copy for usize {}
"#;

fn clean(source: &str, function: &str) {
    check(BLAZE, source, function, |v| {
        assert!(v.is_clean() && v.undecided.is_empty() && v.reads.is_some(), "{function}: {v:?}");
    });
}

fn diagnostic(source: &str, function: &str, code: DiagCode) {
    check(BLAZE, source, function, |v| {
        assert!(v.gaps.is_empty() && v.refused.is_none() && v.undecided.is_empty(), "{function}: {v:?}");
        assert!(v.diagnostics.iter().any(|d| d.code == code.code()), "{function}: {v:?}");
    });
}

const PATTERNS: &str = r#"
enum Maybe { Some(i32), None }
use Maybe::Some;
enum Token { A, B, C }
use Token::{A, B};
fn positive(x: Maybe) -> i32 {
    if x is Some(v) && v > 0 { v } else { 0 }
}
fn first(x: Maybe) -> i32 {
    while x is Some(n) { return n; }
    0
}
fn accepts(tok: Token) -> bool { tok is (A | B) }
"#;

#[test]
fn is_bindings_reach_the_guard_and_loop_and_or_patterns_produce_bool() {
    check_borrows(BLAZE, &format!("{HEAD}{PATTERNS}"), &[
        ("positive", None), ("first", None), ("accepts", None),
    ]);
}

const DEFAULTS: &str = r#"
impl Copy for u32 {}
fn f(x: i32 = 1 + 2 + 3) -> i32 { x }
fn compound() -> i32 { f() }
fn connect(host: u32, timeout: u32 = 5000) -> u32 {
    if host == 1 { timeout } else { 0 }
}
fn omitted() -> u32 { connect(1) }
fn explicit() -> u32 { connect(1, timeout: 17) }
fn reordered() -> u32 { connect(timeout: 23, host: 1) }
fn custom(host: u32, timeout: u32 = 5000, retries: u32 = 2) -> u32 {
    if retries == 4 { connect(host, timeout: timeout) } else { 0 }
}
fn skipped() -> u32 { custom(1, retries: 4) }
"#;

#[test]
fn direct_defaults_preserve_formal_slots() {
    clean(&format!("{HEAD}fn size(n: usize = 1) -> usize {{ n }}"), "size");
    let source = format!("{HEAD}{DEFAULTS}fn missing() -> u32 {{ connect(timeout: 9) }}");
    check_borrows(BLAZE, &source, &[
        ("f", None), ("compound", None),
        ("connect", None), ("omitted", None), ("explicit", None), ("reordered", None),
        ("custom", None), ("skipped", None),
    ]);
    diagnostic(&source, "missing", DiagCode::MissingArgLabel);
    for (parameter, reason) in [
        ("b: i32 = false", DiagCode::Mismatch.code()),
        ("b: (i32, i32) = (1, 2)", "non-scalar parameter default expression"),
    ] {
        let invalid = format!("{HEAD}fn wrong(a: i32, {parameter}) -> bool {{ true }}");
        check(BLAZE, &invalid, "wrong", |v| {
            assert!(!v.is_clean() && format!("{v:?}").contains(reason), "{parameter}: {v:?}");
        });
    }
}

#[test]
fn refined_defaults_must_belong_to_the_declared_range() {
    let source = format!("{HEAD}type Port = u16 where |p| p >= 1;");
    let valid = format!("{source}fn listen(port: Port = 443) -> Port {{ port }} fn https() -> Port {{ listen() }}");
    clean(&valid, "listen");
    clean(&valid, "https");
    let invalid = format!("{source}fn bad_port(port: Port = 0) -> Port {{ port }}");
    check(BLAZE, &invalid, "bad_port", |v| {
        assert!(!v.is_clean() && format!("{v:?}").contains("a scalar default outside its parameter type"), "{v:?}");
    });
}

#[test]
fn nonzero_defaults_accept_the_second_range_and_reject_the_gap() {
    let source = format!("{HEAD}type NonZero = i32 where self != 0;");
    let valid = format!("{source}fn take(n: NonZero = 8) -> NonZero {{ n }} fn omitted() -> NonZero {{ take() }}");
    clean(&valid, "take");
    clean(&valid, "omitted");
    let invalid = format!("{source}fn bad(n: NonZero = 0) -> NonZero {{ n }}");
    check(BLAZE, &invalid, "bad", |v| {
        assert!(!v.is_clean() && format!("{v:?}").contains("a scalar default outside its parameter type"), "{v:?}");
    });
}

#[test]
fn cached_calls_restore_omissions_and_permutations() {
    // Only the second source argument carries the returned loan. Replaying in
    // source order would attach the return lifetime to a boolean instead.
    let source = format!("{HEAD}{DEFAULTS}{}", r#"
fn retain<'a>(kept: &'a i32, flag: bool, limit: u32 = 37) -> &'a i32 { kept }
fn conflict(mut value: i32) -> i32 {
    let loan = retain(flag: true, kept: &value);
    let other = &mut value;
    *other = 1;
    *loan
}
"#);
    with_names(BLAZE, &source, |names| {
        let files = [SourceFile { path: "src/main.rs", text: &source }];
        let alloc = blaze_own::testing::heap().alloc();
        let frame = must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "inference frame");
        let mut world = must_ok(ProjectWorld::new(names, &frame, &files, alloc), "front2");
        let cases: &[(&str, &[usize], &[Option<u128>])] = &[
            ("omitted", &[0, usize::MAX], &[None, Some(5000)]),
            ("reordered", &[1, 0], &[None, Some(5000)]),
            ("skipped", &[0, usize::MAX, 1], &[None, Some(5000), Some(2)]),
            ("compound", &[usize::MAX], &[Some(6)]),
            ("conflict", &[1, 0, usize::MAX], &[None, None, Some(37)]),
        ];
        for &(name, inverse, defaults) in cases {
            let key = names.items(0).find_map(|(key, _, _)| (names.item_text(key)?.name == Some(name)).then_some(key));
            let body = BodyRef::Free(must_some(key, name));
            let mut live = None;
            let (types, borrows) = must_some(world.check_borrows_inspecting_calls(body, None, &mut |call, key, plan, bits| {
                assert!(live.is_none(), "{name}: unexpected second call");
                let plan = must_some(plan, name);
                assert_eq!(plan.param_to_source.as_slice(), inverse, "{name}");
                assert_eq!(bits, defaults, "{name}");
                live = Some((call, key, plan.source_order.as_slice().to_vec(), plan.param_to_source.as_slice().to_vec(), bits.to_vec()));
            }, alloc), name);
            let (live_call, live_key, slots, params, scalars) = must_some(live, name);
            assert!(types.is_clean() && types.undecided.is_empty(), "{name}: {types:?}");
            let bytes = must_ok(must_some(types.typed.as_ref(), name).as_ref(), name);
            let checked = must_ok(checked_record::decode(bytes, alloc), name);
            let fresh_frame = must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "replay frame");
            let mut fresh = must_ok(ProjectWorld::new(names, &fresh_frame, &files, alloc), "replay world");
            let mut restored = false;
            let (replayed, loans) = must_some(fresh.check_borrows_inspecting_calls(body, Some(&checked), &mut |call, key, plan, bits| {
                assert!(!restored, "{name}: unexpected second call");
                restored = true;
                assert_eq!((call, key), (live_call, live_key), "{name}");
                assert_eq!(bits, scalars.as_slice(), "{name}");
                // Unlabeled positional prefixes have an implicit identity map
                // on replay. Every labeled call must restore both columns.
                if let Some(plan) = plan {
                    assert_eq!(plan.source_order.as_slice(), slots.as_slice(), "{name}");
                    assert_eq!(plan.param_to_source.as_slice(), params.as_slice(), "{name}");
                } else {
                    assert!(matches!(name, "omitted" | "compound"), "{name}");
                }
            }, alloc), name);
            assert!(restored, "{name}: no replayed call");
            assert!(replayed.is_clean() && replayed.reads.is_none(), "{name}: {replayed:?}");
            for verdict in [&borrows, &loans] {
                assert!(verdict.refused.is_none(), "{name}: {verdict:?}");
                if name == "conflict" {
                    assert!(verdict.findings.iter().any(|d| d.code == "E0502"), "{name}: {verdict:?}");
                } else {
                    assert!(verdict.is_clean(), "{name}: {verdict:?}");
                }
            }
        }
    });
}

#[test]
fn singleton_union_keeps_the_surviving_reference_region() {
    let source = format!("{HEAD}{}", r#"
fn take<'a, T>(x: &'a T | !) -> &'a T { x }
fn give<'a, T>(x: &'a T) -> &'a T | ! { x }
fn duplicate<'a, T>(x: ! | (&'a T | &'a T)) -> &'a T { x }
fn escapes() -> &'static i32 { let local = 1i32; give(take(&local)) }
fn duplicate_escapes() -> &'static i32 { let local = 1i32; duplicate(&local) }
"#);
    check_borrows(BLAZE, &source, &[
        ("take", None), ("give", None), ("duplicate", None), ("escapes", Some("E0515")),
        ("duplicate_escapes", Some("E0515")),
    ]);
}

#[test]
fn union_rejects_distinct_regions_on_identical_erased_members() {
    for members in [
        "&'a T | &'b T",
        "&'b T | &'a T",
        "(&'a T | bool) | (&'b T | bool)",
        "(for<'x, 'y> fn(&'x T, &'y T)) | (for<'x, 'y> fn(&'y T, &'x T))",
    ] {
        let source = format!("{HEAD}fn probe<'a, 'b, T>(x: {members}) {{}}");
        check(BLAZE, &source, "probe", |v| {
            assert!(!v.is_clean() && format!("{v:?}").contains("different lifetimes or binders"),
                "{members}: {v:?}");
        });
    }
    let source = format!("{HEAD}fn probe<T>(x: (fn() | (for<'x> fn(&'x T))) | (for<'y> fn(&'y T))) {{}}");
    clean(&source, "probe");
}

#[test]
fn bounds_grant_only_authorizes_the_declared_hazard() {
    let source = format!("{HEAD}{}", r#"
unsafe(bounds) fn unchecked() -> i32 { 42 }
unsafe(ffi) fn foreign() -> i32 { 42 }
#[rustc_intrinsic]
unsafe fn slice_get_unchecked(slice: &[i32], index: usize) -> &i32;
unsafe extern "C" { fn imported() -> i32; }
fn permitted() -> i32 { unsafe(bounds) { unchecked() } }
fn element(xs: &[i32]) -> &i32 { unsafe(bounds) { slice_get_unchecked(xs, 0) } }
fn wrong_grant(xs: &[i32]) -> &i32 { unsafe(ptr) { slice_get_unchecked(xs, 0) } }
fn pointer(p: *const i32) -> i32 { unsafe(bounds) { *p } }
fn foreign_call() -> i32 { unsafe(bounds) { foreign() } }
fn imported_call() -> i32 { unsafe(bounds) { imported() } }
fn no_grant() -> i32 { unchecked() }
"#);
    clean(&source, "permitted");
    clean(&source, "element");
    for name in ["pointer", "foreign_call", "imported_call", "no_grant", "wrong_grant"] {
        diagnostic(&source, name, DiagCode::RequiresUnsafe);
    }
}

// The no-core Try lang items make this local Result recognizable to typeck.
const RESULTS: &str = r#"
enum Infallible {}
#[lang = "ControlFlow"]
enum ControlFlow<B, C> {
    #[lang = "Continue"] Continue(C),
    #[lang = "Break"] Break(B),
}
#[lang = "from"]
trait From<T> { fn from(value: T) -> Self; }
impl<T> From<T> for T { fn from(value: T) -> Self { value } }
#[lang = "FromResidual"]
trait FromResidual<R = <Self as Try>::Residual> {
    #[lang = "from_residual"] fn from_residual(residual: R) -> Self;
}
#[lang = "Try"]
trait Try: FromResidual {
    type Output;
    type Residual;
    #[lang = "branch"] fn branch(self) -> ControlFlow<Self::Residual, Self::Output>;
}
enum Result<T, E> { Ok(T), Err(E) }
impl<T, E> Try for Result<T, E> {
    type Output = T;
    type Residual = Result<Infallible, E>;
    fn branch(self) -> ControlFlow<Self::Residual, Self::Output> {
        match self {
            Result::Ok(v) => ControlFlow::Continue(v),
            Result::Err(e) => ControlFlow::Break(Result::Err(e)),
        }
    }
}
impl<T, E, F: From<E>> FromResidual<Result<Infallible, E>> for Result<T, F> {
    fn from_residual(residual: Result<Infallible, E>) -> Self {
        match residual {
            Result::Err(e) => Result::Err(From::from(e)),
            Result::Ok(x) => match x {},
        }
    }
}
struct Read(i32);
struct Parse(i32);
struct Timeout(i32);
fn read(mode: i32) -> Result<i32, _> {
    if mode == 1 { return Result::Err(Read(11)); }
    if mode == 2 { return Result::Err(Parse(22)); }
    Result::Ok(42)
}
pub fn load(mode: i32) -> Result<i32, _> {
    if mode == 3 { return Result::Err(Timeout(33)); }
    let value = read(mode)?;
    Result::Ok(value)
}
fn dispatch(mode: i32) -> i32 {
    match load(mode) {
        Result::Ok(v) => v,
        Result::Err(e) => match e {
            t: Timeout => t.0,
            rest => match rest {
                r: Read => r.0,
                p => p.0,
            },
        },
    }
}
"#;

#[test]
fn inferred_public_and_private_errors_keep_try_and_residual_columns() {
    let source = format!("{HEAD}{RESULTS}");
    clean(&source, "read");
    with_names(BLAZE, &source, |names| {
        let files = [SourceFile { path: "src/main.rs", text: &source }];
        let alloc = blaze_own::testing::heap().alloc();
        let frame = must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "inference frame");
        let mut world = must_ok(ProjectWorld::new(names, &frame, &files, alloc), "front2");
        for name in ["load", "dispatch"] {
            let key = names.items(0).find_map(|(key, _, _)| (names.item_text(key)?.name == Some(name)).then_some(key));
            let body = BodyRef::Free(must_some(key, name));
            let (types, borrows) = world.check_borrows(body, alloc);
            assert!(types.is_clean() && borrows.is_clean(), "{name}: {types:?} {borrows:?}");
            let bytes = must_ok(must_some(types.typed.as_ref(), name).as_ref(), name);
            let checked = must_ok(checked_record::decode(bytes, alloc), name);
            if name == "load" {
                let count = must_ok(u32::try_from(checked.expr_ty.len()), name);
                assert!((0..count).any(|id| matches!(
                    checked.try_adjustment_of(ExprId(id)), Some((AdjustKind::UnionWiden, _))
                )));
            } else {
                let count = must_ok(u32::try_from(checked.pat_ty.len()), name);
                assert!((0..count).any(|id| checked.union_pat_of(PatId(id)) == Some(UnionPat::Residual)));
            }
        }
    });
}

#[test]
fn explicit_variance_checks_field_positions() {
    let source = format!("{HEAD}{}", r#"
struct Producer<out T>(T);
struct Consumer<in T>(fn(T));
struct Cell<inv T>(*mut T);
fn produce(x: Producer<i32>) -> i32 { x.0 }
fn consume(x: Consumer<i32>) -> fn(i32) { x.0 }
fn cell(x: Cell<i32>) -> *mut i32 { x.0 }
"#);
    for name in ["produce", "consume", "cell"] {
        clean(&source, name);
    }
    for (declaration, reason) in [
        ("struct Bad<out T>(fn(T));", "CovariantParamInContravariantPosition"),
        ("struct Bad<in T>(T);", "ContravariantParamInCovariantPosition"),
        ("struct Bad<out T>(*mut T);", "CovariantParamInInvariantPosition"),
        ("struct Inner<inv T>(T); struct Bad<out T>(Inner<T>);", "CovariantParamInInvariantPosition"),
    ] {
        let bad = format!("{HEAD}{declaration} fn probe(x: Bad<i32>) {{ let field = x.0; }}");
        check(BLAZE, &bad, "probe", |v| {
            assert!(!v.is_clean() && format!("{v:?}").contains(reason), "{declaration}: {v:?}");
        });
    }
}

#[test]
fn borrowed_capability_trait_reports_a_semantic_finding() {
    use blaze_typeck::semantic_lints::{GenericParamRole, SemanticLintDetail, SemanticLintFinding, SemanticLintKind};

    let observe = |attribute: &str, marked: bool| {
        let source = format!("{HEAD}{attribute}{}", r#"
trait Clock {}
fn observe<T: Clock>(clock: &T) {}
fn store<T: Clock>(clock: T) -> T { clock }
"#);
        with_names(BLAZE, &source, |names| {
            let files = [SourceFile { path: "src/main.rs", text: &source }];
            let alloc = blaze_own::testing::heap().alloc();
            let frame = must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "inference frame");
            let mut world = must_ok(ProjectWorld::new(names, &frame, &files, alloc), "front2");
            let key = |name: &str| must_some(names.items(0).find_map(|(item, _, _)| {
                (names.item_text(item)?.name == Some(name)).then_some(item)
            }), name);
            let clock = checker_of(key("Clock"));
            let mut inspect = |name: &str, expected: bool| {
                let body = BodyRef::Free(key(name));
                let (v, borrows) = world.check_borrows(body, alloc);
                assert!(v.is_clean() && v.reads.is_some() && borrows.is_clean(), "{name}: {v:?} {borrows:?}");
                assert!(v.findings.is_empty(), "{name}: {v:?}");
                if expected {
                    assert!(matches!(v.semantic_advisories.as_slice(), [SemanticLintFinding {
                        kind: SemanticLintKind::CapabilityGenericShouldUseUsingOrDyn,
                        detail: SemanticLintDetail::Capability {
                            param_index: 0, trait_bound, role: GenericParamRole::RuntimeCapability,
                        }, ..
                    }] if *trait_bound == clock), "{name}: {v:?}");
                } else {
                    assert!(v.semantic_advisories.is_empty(), "{name}: {v:?}");
                }
                let bytes = must_ok(must_some(v.typed.as_ref(), name).as_ref(), name);
                let checked = must_ok(checked_record::decode(bytes, alloc), name);
                let (replayed, _) = must_some(world.check_borrows_from_checked(body, &checked, alloc), name);
                assert!(replayed.findings.is_empty(), "{name}: {replayed:?}");
                assert_eq!(replayed.semantic_advisories.as_slice(), v.semantic_advisories.as_slice(), "{name}");
                v
            };
            let observed = inspect("observe", marked);
            inspect("store", false);
            let facts = must_ok(observed.facts.as_ref(), "observe facts");
            let row = must_some(facts.about(FactKind::Attrs, clock.0).next(), "Clock attributes");
            must_some(row.answer, "Clock attributes answer")
        })
    };
    assert_ne!(observe("#[blaze::capability]", true), observe("", false));
}

#[test]
fn integer_refinements_require_the_declared_value() {
    for declaration in [
        "type X = u8 where true == 1; fn f(x: X) {}",
        "type X = u8 where other > 0; fn f(x: X) {}",
        "type X = u8 where |p| 1 <= p && other < 10; fn f(x: X) {}",
        "type X = u8 where |is| is > 0; fn f(x: X) {}",
        "fn f(x: u8, y: u8 where x > 0) {}",
    ] {
        check(BLAZE, &format!("{HEAD}{declaration}"), "f", |v| {
            assert!(!v.is_clean() && format!("{v:?}").contains("unsupported integer refinement predicate"),
                "{declaration}: {v:?}");
        });
    }
    clean(&format!("{HEAD}type X = u8 where self > 0; fn f(x: X) {{}}"), "f");
    clean(&format!("{HEAD}fn f(x: u8, y: u8 where 0 < y) {{}}"), "f");
    clean(&format!("{HEAD}fn f(cfg: u8 where cfg > 0) {{}}"), "f");
}

#[test]
fn integer_refinement_can_exclude_u128_max() {
    let source = format!("{HEAD}{}", r#"
type NonMax = u128 where self != 340282366920938463463374607431768211455;
fn last() -> NonMax { 340282366920938463463374607431768211454 }
fn excluded() -> NonMax { 340282366920938463463374607431768211455 }
"#);
    clean(&source, "last");
    diagnostic(&source, "excluded", DiagCode::Mismatch);
}

#[test]
fn integer_coercion_requires_the_entire_refined_domain_to_fit() {
    let source = format!("{HEAD}{}", r#"
impl Copy for u32 {}
type Port = u16 where |p| p >= 1;
type Byte = i32 is 0..=255;
type TooWide = i32 is 0..=256;
fn https() -> Port { 443 }
fn zero() -> Port { 0 }
fn widen(p: Port) -> u32 { p }
fn address(n: u32) -> usize { n }
fn fits(x: Byte) -> u8 { x }
fn loses(x: TooWide) -> u8 { x }
"#);
    for name in ["https", "widen", "address", "fits"] {
        clean(&source, name);
    }
    for name in ["zero", "loses"] {
        diagnostic(&source, name, DiagCode::Mismatch);
    }
}

const VALUES: &str = r#"
struct Left(i32);
struct Right(i32);
fn count<comptime N: usize>() -> usize { N }
fn choose(left: bool) -> Left | Right {
    if left { Left(42) } else { Right(7) }
}
fn payload(value: Left | (Right | Left)) -> i32 {
    match value { l: Left => l.0, r => r.0 }
}
fn probe() -> i32 { payload(choose(count::<4>() == 4)) }
"#;

#[test]
fn comptime_argument_and_flat_value_union() {
    let source = format!("{HEAD}{VALUES}");
    for name in ["count", "choose", "payload", "probe"] {
        clean(&source, name);
    }
}

#[test]
fn callable_contract_and_explicit_receiver_view() {
    let source = format!("{HEAD}{}", r#"
fn apply(cb: fn[&](i32) -> i32 / {}) -> i32 / {} { cb(42) }
fn identity(x: i32) -> i32 / {} { x }
fn invoke() -> i32 / {} { apply(identity) }
struct State { a: i32, b: i32, c: i32 }
impl State {
    fn update(&mut self.{a, b}) { self.a = 1; self.b = 2; }
}
fn disjoint(mut s: State) { let c = &mut s.c; s.update(); *c = 42; }
fn overlaps(mut s: State) { let b = &mut s.b; s.update(); *b = 42; }
"#);
    for name in ["apply", "invoke", "update"] {
        clean(&source, name);
    }
    check_borrows(BLAZE, &source, &[("disjoint", None), ("overlaps", Some("E0499"))]);
}

#[cfg(all(target_arch = "aarch64", target_pointer_width = "64", any(target_os = "macos", target_os = "linux")))]
#[test]
fn execute_defaults_and_reordered_arguments() -> Result<(), blaze_ladder::run::RunError> {
    assert_eq!(super::jit::execute(BLAZE, DEFAULTS, "f()")?, 6);
    let body = "if omitted() == 5000 && explicit() == 17 && reordered() == 23 && skipped() == 5000 { 42 } else { 0 }";
    assert_eq!(super::jit::execute(BLAZE, DEFAULTS, body)?, 42);
    Ok(())
}

#[cfg(all(target_arch = "aarch64", target_pointer_width = "64", any(target_os = "macos", target_os = "linux")))]
#[test]
fn execute_typed_scalar_defaults() -> Result<(), blaze_ladder::run::RunError> {
    let items = r#"
impl Copy for char {}
impl Copy for f32 {}
impl Copy for u32 {}
const BASE: u32 = 7;
fn scaled(x: u32 = (BASE + 3) * 4, enabled: bool = !false) -> u32 { if enabled { x } else { 0 } }
fn negative(x: i32 = -(1 + 2) * 3) -> i32 { x }
fn letter(x: char = 'K') -> char { x }
fn fraction(x: f32 = 1.5f32) -> f32 { x }
"#;
    let body = r#"
        if scaled() == 40 && negative() == -9 && letter() == 'K' && fraction() == 1.5f32 {
            42
        } else { 0 }
    "#;
    assert_eq!(super::jit::execute(BLAZE, items, body)?, 42);
    Ok(())
}

#[cfg(all(target_arch = "aarch64", target_pointer_width = "64", any(target_os = "macos", target_os = "linux")))]
#[test]
fn execute_is_patterns_on_matching_and_failing_paths() -> Result<(), blaze_ladder::run::RunError> {
    let body = r#"
        if positive(Some(42)) == 42 && positive(Some(0)) == 0 && first(Some(7)) == 7
            && first(Maybe::None) == 0 && accepts(A) && accepts(B) && !accepts(Token::C) {
            42
        } else { 0 }
    "#;
    assert_eq!(super::jit::execute(BLAZE, PATTERNS, body)?, 42);
    Ok(())
}

#[cfg(all(target_arch = "aarch64", target_pointer_width = "64", any(target_os = "macos", target_os = "linux")))]
#[test]
fn execute_widened_errors_and_nested_residual_match() -> Result<(), blaze_ladder::run::RunError> {
    let body = "if dispatch(1) == 11 && dispatch(2) == 22 && dispatch(3) == 33 { dispatch(0) } else { 0 }";
    assert_eq!(super::jit::execute(BLAZE, RESULTS, body)?, 42);
    Ok(())
}
