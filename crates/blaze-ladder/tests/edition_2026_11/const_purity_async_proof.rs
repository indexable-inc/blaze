//! Const evaluation uses real source records and the same unit edition as body checking.

use super::assertions::{must_err, must_ok, must_some};
use super::check::{check, with_names};
use blaze_air::const_eval_seam::{ConstPurityVerdict, ConstTryKind, ConstTryPayload, ConstUsingCaps};
use blaze_driver::world_hooks::ConstCallDecision;
use blaze_effects::EffectSet;
use blaze_id::{ContentId, CrateItemKey};
use blaze_ladder::crates::{program_implicit, syntax_of};
use blaze_ladder::front2::Front2;
use blaze_ladder::front2::check::{BuildOrder, Records};
use blaze_ladder::front2::consts::{ConstFail, Consts, int_of};
use blaze_ladder::front2::heads::{HeadError, Store, Want};
use blaze_ladder::front2::project::{BodyRef, ProjectWorld};
use blaze_ladder::front2::types::Why;
use blaze_ladder::refusal::SourceFile;
use blaze_scope::body_macros::Prepares;
use blaze_scope::graph::Sysroot;
use blaze_scope::names::Written;
use blaze_scope::resolve::{CrateInput, Names, SourceTexts, resolve_crates};
use blaze_scope::task::Serial;
use blaze_surface::{Namespace, PathKind};
use blaze_typeck::DiagCode;
use blaze_unit_graph::{UnitKind, implicit};
use edition::{BlazeEdition, PackageEdition};

const BLAZE: &str = BlazeEdition::Blaze2026_11.manifest();
const HEADER: &str = r#"#![feature(no_core, lang_items, blaze_verify)]
#![no_core]
#![no_main]
#[lang = "sized"] trait Sized {}
#[lang = "copy"] trait Copy {}
impl Copy for i32 {}
"#;

// The no-core fixture supplies the lang items ZIR uses at a question mark.
// Keep the residual concrete so the error payload can be checked after evaluation.
const PARSER: &str = r#"
enum Result { Ok(i32), Err(i32) }
#[lang = "ControlFlow"]
enum ControlFlow {
    #[lang = "Continue"] Continue(i32),
    #[lang = "Break"] Break(Result),
}
#[lang = "Try"]
trait Try {
    #[lang = "branch"] fn branch(self) -> ControlFlow;
}
impl Try for Result {
    fn branch(self) -> ControlFlow {
        match self {
            Result::Ok(n) => ControlFlow::Continue(n),
            Result::Err(e) => ControlFlow::Break(Result::Err(e)),
        }
    }
}
#[lang = "FromResidual"]
trait FromResidual {
    #[lang = "from_residual"] fn from_residual(residual: Result) -> Self;
}
trait FromStr { fn from_str(raw: &str) -> Result; }
struct Number;
impl FromStr for Number {
    fn from_str(raw: &str) -> Result {
        match raw { "42" => Result::Ok(42), other => Result::Err(17) }
    }
}
trait Parse { fn parse(self) -> Result; }
impl Parse for &str {
    fn parse(self) -> Result { Number::from_str(self) }
}
fn parse_num(raw: &str) -> Result { raw.parse() }
"#;

fn evaluate(initializer: &str) -> Result<u128, ConstFail> {
    let source = format!("{HEADER}{PARSER}\n{initializer}");
    with_names(BLAZE, &source, |names| evaluate_p(names, &source))
}

fn evaluate_p(names: &Names<'_>, source: &str) -> Result<u128, ConstFail> {
    let files = [SourceFile { path: "src/main.rs", text: source }];
    let alloc = blaze_own::testing::heap().alloc();
    let frame = must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "inference frame");
    let mut front = must_ok(Front2::new(names, &frame, &files, alloc), "front2");
    let mut store = Store::new(front.index.lang("sized"), front.frame, alloc);
    let path = Written { kind: PathKind::Plain, segments: &["P"] };
    let def = must_ok(names.item_at(names.root(0), Namespace::Values, path, alloc), "P").def;
    let key = must_ok(front.keys.item(def.key), "P's checker key");
    let mut buckets = None;
    let mut records = Records {
        names,
        keys: &mut front.keys,
        index: &front.index,
        store: &mut store,
        buckets: &mut buckets,
        order: BuildOrder::AsAsked,
        consts: None,
    };
    let mut consts = Consts::new_in(alloc);
    let prepared = Prepares::new_in(blaze_own::testing::bump());
    let record = consts.value(&mut records, prepared, key)?;
    Ok(must_some(int_of(record), "P must be an integer"))
}

#[test]
fn unmarked_dependency_uses_its_defining_edition() {
    struct Sources<'a>(&'a str);
    impl<'a> SourceTexts<'a> for Sources<'a> {
        fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
            if krate == 0 && path == "/app/src/main.rs" {
                return Some(self.0);
            }
            (krate == 1 && path == "/dep/src/lib.rs").then_some(r#"#![no_core]
pub fn answer() -> i32 { 42 }
pub struct State { pub a: i32, pub b: i32 }
impl State {
    pub fn bump_a(&mut self) { self.a = 1; }
}
"#)
        }
    }
    let source = format!(r#"{HEADER}const P: i32 = dep::answer();
fn mutable_b(mut s: dep::State) {{
    let held = &mut s.b;
    s.bump_a();
    *held = 42;
}}
"#);
    let app = must_ok(PackageEdition::of_manifest(BLAZE), "app edition");
    for spelling in ["2024", BLAZE] {
        let dep = must_ok(PackageEdition::of_manifest(spelling), "dependency edition");
        let crates = [
            CrateInput {
                name: "app",
                key: CrateItemKey(ContentId::of("const caller", b"app")),
                edition: syntax_of(app),
                implicit: program_implicit(app),
                root: "/app/src/main.rs",
                shown_from: "/app/",
                features: &[],
                deps: &[("dep", 1)],
                cfg: &[("target_pointer_width", Some("64")), ("target_arch", Some("aarch64"))],
                script: None,
            },
            CrateInput {
                name: "dep",
                key: CrateItemKey(ContentId::of("const callee", spelling.as_bytes())),
                edition: syntax_of(dep),
                implicit: implicit(dep, &UnitKind::Lib),
                root: "/dep/src/lib.rs",
                shown_from: "/dep/",
                features: &[],
                deps: &[],
                cfg: &[("target_pointer_width", Some("64")), ("target_arch", Some("aarch64"))],
                script: None,
            },
        ];
        let names = must_ok(resolve_crates(&crates, Sysroot::default(), &Sources(&source), &Serial,
            blaze_own::testing::bump()), "resolve app and dep");
        let files = [SourceFile { path: "src/main.rs", text: &source }];
        let alloc = blaze_own::testing::heap().alloc();
        let frame = must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "inference frame");
        let mut world = must_ok(ProjectWorld::new(&names, &frame, &files, alloc), "front2");
        let path = Written { kind: PathKind::Plain, segments: &["P"] };
        let item = must_ok(names.item_at(names.root(0), Namespace::Values, path, alloc), "P");
        let verdict = world.check(BodyRef::Free(item.def.key), alloc);
        if spelling == BLAZE {
            assert!(verdict.is_clean() && verdict.undecided.is_empty(), "{verdict:?}");
            assert_eq!(must_ok(evaluate_p(&names, &source), "Blaze dependency"), 42);
        } else {
            assert!(verdict.diagnostics.iter().any(|d| d.code == DiagCode::ConstCallImpure.code()),
                "{verdict:?}");
        }

        let path = Written { kind: PathKind::Plain, segments: &["mutable_b"] };
        let caller = must_ok(names.item_at(names.root(0), Namespace::Values, path, alloc), "mutable_b");
        let (types, borrows) = world.check_borrows(BodyRef::Free(caller.def.key), alloc);
        assert!(types.is_clean() && types.undecided.is_empty() && borrows.refused.is_none(),
            "{spelling} {types:?} {borrows:?}");
        if spelling == BLAZE {
            assert!(borrows.is_clean(), "{spelling} {borrows:?}");
        } else {
            assert!(borrows.findings.iter().any(|d| d.code == "E0499"), "{spelling} {borrows:?}");
        }
    }
}

#[test]
fn evaluator_rechecks_the_selected_impl_after_generic_dispatch() {
    // Checking the generic function sees the trait signature. Only the
    // evaluator sees the selected implementation after substituting T.
    let items = r#"
trait Answer { fn answer() -> i32; }
struct NumberSource;
impl Answer for NumberSource { fn answer() -> i32 / {state} { 42 } }
fn read<T: Answer>() -> i32 { T::answer() }
const P: i32 = read::<NumberSource>();
"#;
    let failure = must_err(evaluate(items), "impure impl");
    let ConstFail::Purity { decision, .. } = &failure else { panic!("{failure:?}") };
    assert_eq!(*decision, ConstCallDecision::Evaluated(ConstPurityVerdict::RejectedImpure {
        intrinsic_effect_bits: EffectSet::STATE.bits(),
        host_caps: ConstUsingCaps::EMPTY,
    }));
    assert_eq!(must_ok(evaluate(&items.replace("{state}", "{}")), "pure impl"), 42);
}

#[test]
fn unmarked_from_str_and_try_evaluate_in_the_unit() {
    for item in [
        r#"const P: i32 = "42".parse()?;"#,
        r#"const P: i32 = parse_num("42")?;"#,
        r#"const P: i32 = const { "42".parse()? };"#,
    ] {
        assert_eq!(must_ok(evaluate(item), item), 42, "{item}");
    }
}

#[test]
fn residual_keeps_the_error_and_question_expression() {
    let item = r#"const P: i32 = "bad".parse()?;"#;
    let error = must_err(evaluate(item), item);
    let ConstFail::Try(failure) = &error else { panic!("{error:?}") };
    assert_eq!(failure.kind, ConstTryKind::ResultErr);
    assert_eq!(failure.payload, ConstTryPayload::Int(17));
    let start = must_ok(usize::try_from(failure.span_start), "start");
    let end = must_ok(usize::try_from(failure.span_end), "end");
    assert_eq!(item.get(start..end), Some(r#""bad".parse()?"#));
}

#[test]
fn const_call_denials_follow_the_callers_edition() {
    for (edition, items, code) in [
        ("2024", "fn f() -> i32 { 1 } const P: i32 = f();", DiagCode::NonConstCall),
        (BLAZE, "unsafe fn f() -> i32 { 1 } const P: i32 = unsafe { f() };", DiagCode::NonConstCall),
        (BLAZE, "fn f() -> i32 / {state} { 1 } const P: i32 = f();", DiagCode::ConstCallImpure),
        (BLAZE, "const fn f() -> i32 / {state} { 1 } const P: i32 = f();", DiagCode::ConstCallImpure),
        (BLAZE, "struct Fs; fn f() -> i32 using fs: Fs { 1 } const P: i32 = with fs = Fs { f() };",
            DiagCode::ConstCallImpure),
    ] {
        check(edition, &format!("{HEADER}{items}"), "P", |verdict| {
            assert!(verdict.diagnostics.iter().any(|d| d.code == code.code()), "{items}: {verdict:?}");
        });
    }
}

#[test]
fn inline_const_checks_its_owning_function_like_any_other_callee() {
    // The untaken branch needs a const-eligible signature without recursing at evaluation.
    for row in ["", "/ {state}"] {
        let source = format!("{HEADER}fn probe() -> i32 {row} {{ const {{ if false {{ probe() }} else {{ 42 }} }} }}");
        check(BLAZE, &source, "probe", |v| {
            if row.is_empty() {
                assert!(v.is_clean() && v.undecided.is_empty() && v.reads.is_some(), "{v:?}");
            } else {
                assert!(v.diagnostics.iter().any(|d| d.code == DiagCode::ConstCallImpure.code()), "{v:?}");
            }
        });
    }
}

#[test]
fn async_syntax_is_denied_per_site_only_in_blaze() {
    for ret in ["i32", "impl Copy"] {
        check(BLAZE, &format!("{HEADER}async fn probe() -> {ret} {{ 42 }}"), "probe", |v| {
            assert!(v.diagnostics.iter().any(|d| d.code == DiagCode::BlazeEditionAsyncDenied.code()), "{v:?}");
        });
    }
    const FUTURE: &str = r#"
pub mod future {
    #[lang = "future_trait"] pub trait Future { #[lang = "future_output"] type Output; }
    pub trait IntoFuture {
        type Output;
        type IntoFuture: Future<Output = Self::Output>;
        #[lang = "into_future"] fn into_future(self) -> Self::IntoFuture;
    }
    impl<F: Future> IntoFuture for F {
        type Output = F::Output;
        type IntoFuture = F;
        fn into_future(self) -> F { self }
    }
}
async fn foo() {}
"#;
    for (item, sites) in [
        ("async fn probe() {}", 1),
        ("fn probe() { let task = async {}; }", 1),
        ("async fn probe() { foo().await; }", 2),
    ] {
        let source = format!("{HEADER}{FUTURE}{item}");
        check("2024", &source, "probe", |v| {
            assert!(v.is_clean() && v.reads.is_some() && v.undecided.is_empty(), "{item}: {v:?}");
        });
        check(BLAZE, &source, "probe", |v| {
            let denied = DiagCode::BlazeEditionAsyncDenied.code();
            assert_eq!(v.diagnostics.iter().filter(|d| d.code == denied).count(), sites, "{item}: {v:?}");
        });
    }
}

#[test]
fn bodyless_async_trait_method_is_denied_at_the_signature() {
    let source = format!("{HEADER}trait T {{ async fn f(); }}");
    with_names(BLAZE, &source, |names| {
        let alloc = blaze_own::testing::heap().alloc();
        let files = [SourceFile { path: "src/main.rs", text: &source }];
        let frame = must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "inference frame");
        let mut front = must_ok(Front2::new(names, &frame, &files, alloc), "front2");
        let mut store = Store::new(front.index.lang("sized"), front.frame, alloc);
        let path = Written { kind: PathKind::Plain, segments: &["T"] };
        let key = must_ok(names.item_at(names.root(0), Namespace::Types, path, alloc), "T").def.key;
        let failure = must_err(store.ensure(names, &mut front.keys, Want::Members(key)), "async trait");
        let HeadError::Item(_, why) = &failure else { panic!("{failure:?}") };
        let Why::Program(message, _) = why.as_ref() else { panic!("{failure:?}") };
        assert!(message.contains(DiagCode::BlazeEditionAsyncDenied.code()), "{failure:?}");
    });
}

#[test]
fn rust_2024_ghost_qualifier_needs_no_verification_expression_gate() {
    let source = r#"#![feature(no_core, lang_items)]
#![no_core]
#![no_main]
#[lang = "sized"] trait Sized {}
ghost fn g() {}
fn run() { g(); }
"#;
    check("2024", source, "run", |v| {
        assert!(v.diagnostics.iter().any(|d| d.code == DiagCode::ModeCall.code()), "{v:?}");
    });
}

#[test]
fn attribute_tokens_do_not_hide_the_ghost_qualifier() {
    let items = "#[cfg_attr(any(), marker(fn))] ghost fn model() {} fn run() { model(); }";
    check(BLAZE, &format!("{HEADER}{items}"), "run", |v| {
        assert!(v.diagnostics.iter().any(|d| d.code == DiagCode::ModeCall.code()), "{v:?}");
    });
}

#[test]
fn proof_trait_default_body_can_call_a_ghost_function() {
    let items = r#"
ghost fn helper(x: i32) -> i32 { x }
trait Law {
    proof fn assoc(a: i32, b: i32, c: i32) { let x = helper(a); }
}
"#;
    let source = format!("{HEADER}{items}");
    for function in ["helper", "assoc"] {
        check(BLAZE, &source, function, |v| {
            assert!(v.is_clean() && v.reads.is_some() && v.undecided.is_empty(), "{function}: {v:?}");
        });
    }
    // A clean proof is meaningful only if the helper kept its erased mode.
    let executable = format!("{source}\nfn run() -> i32 {{ helper(1) }}");
    check(BLAZE, &executable, "run", |v| {
        assert!(v.diagnostics.iter().any(|d| d.code == DiagCode::ModeCall.code()), "{v:?}");
    });
}
