//! A proc-macro library's test harness has `proc_macro` in its extern prelude, the macro
//! side's, as the proc macro has (units/macro_crate.rs).
//!
//! The Reference, "Procedural macros": "Procedural macro crates ... implicitly link to the
//! compiler-provided `proc_macro` crate"; "Extern prelude": crates "provided to the compiler
//! (as with the `--extern` flag with `rustc`) are added to the extern prelude", and the first
//! segment of a `use` path is looked up there. So `use proc_macro::TokenStream;` with no
//! `extern crate` resolves in a proc-macro crate, and names nothing in any other crate.
//!
//! The real case: pm-small (member `mac` with `use proc_macro::TokenStream;` and
//! `#[proc_macro] pub fn same`; member `app` calling `mac::same!`), `blaze check` at f67d68144b:
//! "8e5jm  error[unresolved]  mac/src/lib.rs:1:5  no `proc_macro` in this scope", from `mac`'s
//! library test harness (the check asks test units: every other finding is printed twice).

use blaze_manifest::lock::{Lock, LockId};
use blaze_surface::Namespace;
use blaze_toolchain::ToolchainView;
use blaze_unit_graph::{CfgAtom, Resolver, Text, Unit, UnitDep, UnitGraph, UnitId, UnitKind, implicit, scratch};
use crate::guarded::GuardedVec;
use edition::PackageEdition;

use super::macro_side_names::{HOST, a, toolchain};
use super::{Member, Origin, UnitCrates, unit_crates};
use crate::resolve::{Names, SourceTexts, resolve_crates};
use crate::task::Serial;

const LOCK: &str = r#"version = 4

[[package]]
name = "app"
version = "0.1.0"
dependencies = [
 "pm",
]

[[package]]
name = "pm"
version = "0.1.0"
"#;

/// Both members write the same head: only the proc macro's code may resolve it.
const HEAD: &str = "#![no_core]
use proc_macro::TokenStream;
";

/// The toolchain's `proc_macro`, on either side.
const PROC_MACRO: &str = "#![no_core]
pub struct TokenStream;
";

const EMPTY: &str = "#![no_core]
";

fn t(s: &str) -> Text<'static> {
    Text::from_str_in(s, a())
}

fn edition() -> PackageEdition {
    PackageEdition::of_manifest("2021").expect("an edition")
}

fn unit(package: u32, name: &str, kind: UnitKind<'static>, for_host: bool, deps: &[(&str, u32)]) -> Unit<'static> {
    let mut d = scratch(a());
    for (n, u) in deps {
        d.push(UnitDep { name: t(n), unit: UnitId(*u) });
    }
    let mut cfg = scratch(a());
    cfg.push(CfgAtom::flag("unix", a()));
    Unit {
        package: LockId(package),
        name: t(name),
        version: t("0.1.0"),
        kind,
        for_host,
        feature_side: if for_host { blaze_unit_graph::HostFeatureSide::Host } else { blaze_unit_graph::HostFeatureSide::Target },
        edition: edition(),
        crate_name: t(name),
        root: t("src/lib.rs"),
        features: scratch(a()),
        cfg,
        deps: d,
        build_script: None,
        links: None,
    }
}

/// Units 0 `app` (lib, on `pm`), 1 `pm` (the proc macro), 2 `pm`'s library test harness,
/// 3 `app`'s library test harness: as the unit graph gives them when tests are asked.
fn graph() -> UnitGraph<'static> {
    let mut units = scratch(a());
    units.push(unit(0, "app", UnitKind::Lib, false, &[("pm", 1)]));
    units.push(unit(1, "pm", UnitKind::ProcMacro, true, &[]));
    units.push(unit(1, "pm", UnitKind::Test { bin: None }, false, &[]));
    units.push(unit(0, "app", UnitKind::Test { bin: None }, false, &[("pm", 1)]));
    UnitGraph { units, resolver: Resolver::V3, meta: scratch(a()), left_out: scratch(a()) }
}

struct Texts<'c> {
    texts: GuardedVec<'c, (&'c str, &'static str)>,
}

impl<'c> Texts<'c> {
    fn of(crates: &'c UnitCrates<'_>) -> Texts<'c> {
        let mut texts = GuardedVec::with_capacity_in(crates.crates.len(), a());
        for c in crates.crates.iter() {
            let text = match c.name {
                "app" | "pm" => HEAD,
                "proc_macro" => PROC_MACRO,
                _ => EMPTY,
            };
            texts.push((c.root.as_str(), text));
        }
        Texts { texts }
    }
}

impl<'c> SourceTexts<'c> for Texts<'c> {
    fn read(&self, krate: usize, path: &str) -> Option<&'c str> {
        let (root, text) = self.texts.get(krate)?;
        (*root == path).then_some(*text)
    }
}

/// The list's crate of graph unit `unit`.
fn of_unit(crates: &UnitCrates<'_>, unit: u32) -> usize {
    crates
        .crates
        .iter()
        .position(|c| matches!(c.origin, Origin::Unit(id) if id == UnitId(unit)))
        .unwrap_or_else(|| panic!("no crate of unit {unit}"))
}

/// The crate the root's imported `TokenStream` is of, if the import resolved.
fn imported(names: &Names<'_>, krate: usize) -> Option<usize> {
    let Some(root) = names.try_root(krate) else { panic!("missing fixture crate {krate}") };
    names.try_lookup(root, Namespace::Types, "TokenStream")
        .unwrap_or_else(|error| panic!("read crate root: {error:?}"))
        .and_then(|b| names.crate_of(b.def.key))
}

/// Expected line: `test units::macro_crate_prelude::a_proc_macro_test_harness_has_proc_macro_in_its_extern_prelude ... ok`.
///
/// With the `wasm32-wasip1` cut: `use proc_macro::TokenStream;` in the proc macro `pm` AND in
/// its library test harness names the macro side's `proc_macro` (never the target's); in `app`
/// and its test harness, plain library code, it names nothing. The control removes the cause
/// (the harness given a plain library's inputs, as before units/macro_crate.rs): its import
/// names nothing, pm-small's "no `proc_macro` in this scope".
#[test]
fn a_proc_macro_test_harness_has_proc_macro_in_its_extern_prelude() {
    let lock = Lock::read(LOCK.as_bytes(), a()).expect("the lock");
    let members = [Member::new(LockId(0), "app").expect("a plain dir"), Member::new(LockId(1), "pm").expect("a plain dir")];
    let g = graph();
    let bytes = toolchain(true);
    let view = ToolchainView::open(&bytes, ToolchainView::id_of_bytes(&bytes)).expect("its own id");
    let crates = unit_crates(&g, &lock, &members, view, HOST, a()).expect("the crates");
    assert!(crates.refused.is_empty(), "with the cut, nothing is refused");

    let (app, pm, pm_test, app_test) = (of_unit(&crates, 0), of_unit(&crates, 1), of_unit(&crates, 2), of_unit(&crates, 3));
    let side_proc_macro = crates
        .crates
        .iter()
        .enumerate()
        .skip(crates.macro_from)
        .find(|(_, c)| c.name == "proc_macro")
        .map(|(at, _)| at)
        .expect("the macro side's `proc_macro`");
    for (krate, what) in [(pm, "the proc macro"), (pm_test, "its test harness")] {
        assert!(crates.crates[krate].implicit.proc_macro, "{what} is a proc-macro crate's code");
        assert!(crates.crates[krate].deps.iter().any(|&(name, to)| name == "proc_macro" && to == side_proc_macro), "{what} names the macro side's `proc_macro`");
    }
    for (krate, what) in [(app, "app"), (app_test, "app's test harness")] {
        assert!(!crates.crates[krate].implicit.proc_macro, "{what} is no proc macro's code");
        assert!(crates.crates[krate].deps.iter().all(|&(name, _)| name != "proc_macro"), "{what} has no `proc_macro`");
    }

    {
        let texts = Texts::of(&crates);
        let inputs = crates.inputs();
        let names = resolve_crates(&inputs, crates.sysroot, &texts, &Serial, crate::tests::SyncFrame::leaked()).unwrap_or_else(|e| panic!("resolve_crates: {e}"));
        assert_eq!(imported(&names, pm), Some(side_proc_macro), "`use proc_macro::TokenStream;` in the proc macro");
        assert_eq!(imported(&names, pm_test), Some(side_proc_macro), "the same head in its test harness: pm-small's error gone");
        assert_eq!(imported(&names, app), None, "a plain library has no `proc_macro` in its extern prelude");
        assert_eq!(imported(&names, app_test), None, "nor has its test harness");
    }

    // The control: the cause removed (the harness given a plain library's inputs: its own
    // dependencies, none, and `implicit` of its kind alone).
    let mut control = unit_crates(&g, &lock, &members, view, HOST, a()).expect("the crates");
    control.crates[pm_test].deps.clear();
    control.crates[pm_test].implicit = implicit(edition(), &UnitKind::Test { bin: None });
    {
        let texts = Texts::of(&control);
        let inputs = control.inputs();
        let names = resolve_crates(&inputs, control.sysroot, &texts, &Serial, crate::tests::SyncFrame::leaked()).unwrap_or_else(|e| panic!("resolve_crates: {e}"));
        assert_eq!(imported(&names, pm_test), None, "today's error: no `proc_macro` in this scope");
        assert_eq!(imported(&names, pm), Some(side_proc_macro), "the proc macro itself was never the case");
    }
}

/// Target-side `extern crate proc_macro;` on a non-`proc-macro` Rust library (e.g., `proc_macro2`
/// with `feature = "proc-macro"`):
/// - Positive: with `extern crate proc_macro;`, `proc_macro::TokenStream` resolves to the target
///   toolchain's `proc_macro` crate via `Externs::deps` (NOT `Externs::prelude`), with 0 errors.
/// - Negative control: the exact same non-`proc-macro` library WITHOUT `extern crate proc_macro;`
///   MUST fail to resolve `proc_macro::TokenStream` (proving `proc_macro` is NOT leaked into
///   `Externs::prelude`).
#[test]
fn target_lib_resolves_explicit_extern_crate_proc_macro_and_rejects_unimported() {
    const WITH_EXTERN: &str = "#![no_std]
extern crate proc_macro;
pub use proc_macro::TokenStream;
pub fn id(t: proc_macro::TokenStream) -> proc_macro::TokenStream { t }
";
    const WITHOUT_EXTERN: &str = "#![no_std]
pub use proc_macro::TokenStream;
pub fn id(t: proc_macro::TokenStream) -> proc_macro::TokenStream { t }
";
    let lock = Lock::read(LOCK.as_bytes(), a()).expect("the lock");
    let members = [Member::new(LockId(0), "app").expect("a plain dir")];
    let mut units = scratch(a());
    units.push(unit(0, "app", UnitKind::Lib, false, &[]));
    let g = UnitGraph { units, resolver: Resolver::V3, meta: scratch(a()), left_out: scratch(a()) };
    let bytes = toolchain(false);
    let view = ToolchainView::open(&bytes, ToolchainView::id_of_bytes(&bytes)).expect("its own id");
    let crates = unit_crates(&g, &lock, &members, view, HOST, a()).expect("the crates");
    let app = of_unit(&crates, 0);
    let target_pm = crates.sysroot.proc_macro.expect("target sysroot holds proc_macro").index();
    assert!(!crates.crates[app].implicit.proc_macro, "app is a plain library, not a proc-macro crate");

    let run = |app_src: &'static str| {
        let mut roots = GuardedVec::with_capacity_in(crates.crates.len(), a());
        for c in crates.crates.iter() {
            let text = match c.name {
                "app" => app_src,
                "proc_macro" => PROC_MACRO,
                _ => EMPTY,
            };
            roots.push((c.root.as_str(), text));
        }
        let texts = Texts { texts: roots };
        let inputs = crates.inputs();
        resolve_crates(&inputs, crates.sysroot, &texts, &Serial, crate::tests::SyncFrame::leaked()).unwrap_or_else(|e| panic!("resolve_crates: {e}"))
    };

    // Positive: `extern crate proc_macro;` resolves `proc_macro::TokenStream` cleanly.
    let pos = run(WITH_EXTERN);
    let Ok(id) = u32::try_from(app) else { panic!("fixture index {app} exceeds u32") };
    let attrs = crate::graph::RootAttrs { no_std: true, ..crate::graph::RootAttrs::default() };
    let Some(pos_ext) = pos.graph().try_externs(crate::graph::CrateId(id), attrs) else {
        panic!("missing fixture crate {app}");
    };
    assert!(pos_ext.prelude.iter().all(|d| d.name != "proc_macro"), "proc_macro must NOT be in Externs::prelude");
    assert!(pos_ext.deps.iter().any(|d| d.name == "proc_macro" && d.krate.index() == target_pm), "proc_macro must be in Externs::deps");
    assert_eq!(imported(&pos, app), Some(target_pm), "`extern crate proc_macro;` resolves `proc_macro::TokenStream` to target `proc_macro`");
    let Some(pos_app) = pos.try_krate(app) else { panic!("missing fixture crate {app}") };
    let pos_errors: usize = pos_app.done.values().map(|r| r.scope.0.errors.len()).sum();
    assert_eq!(pos_errors, 0, "expected 0 resolution errors with `extern crate proc_macro;`, notes: {:?}", pos.notes(app));

    // Negative control: without `extern crate proc_macro;`, `proc_macro` is NOT in scope.
    let neg = run(WITHOUT_EXTERN);
    assert_eq!(imported(&neg, app), None, "without `extern crate proc_macro;`, `proc_macro::TokenStream` must NOT resolve");
    let Some(neg_app) = neg.try_krate(app) else { panic!("missing fixture crate {app}") };
    let neg_errors: usize = neg_app.done.values().map(|r| r.scope.0.errors.len()).sum();
    assert!(neg_errors > 0, "expected unresolved error without `extern crate proc_macro;`");
}
