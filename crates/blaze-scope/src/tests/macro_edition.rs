//! Macro policy belongs to the caller's package. File suffixes affect syntax only.

use blaze_expand::{ExpandError, ForbiddenMacroKind};
use blaze_surface::{Edition, Namespace};
use blaze_unit_graph::{Prelude, StdIs};
use edition::BlazeEdition::Blaze2026_11;

use super::entry::{Texts, input, resolved};
use crate::crate_scope::resolve_crate_verified_with;
use crate::graph::Sysroot;
use crate::prepares::Prepares;
use crate::resolve::{CrateInput, ExpandNote, NamesNote, ResolveOpts};
use crate::task::Serial;

pub(super) fn caller(root: &'static str, std: StdIs) -> CrateInput<'static> {
    let mut krate = input("caller", root, &[]);
    krate.edition = Edition::E2024;
    krate.implicit.std = std;
    krate.implicit.prelude = match std {
        StdIs::Rust => Prelude::Rust(edition::Edition::Edition2024),
        StdIs::Bstd(e) => Prelude::Blaze(e),
    };
    krate
}

pub(super) fn refusals(notes: &[NamesNote<'_>], name: &str) -> usize {
    notes.iter().filter(|note| matches!(note, NamesNote::Expand {
        note: ExpandNote::Expand {
            macro_name,
            error: ExpandError::MacrosForbiddenInBlazeEdition {
                edition: Blaze2026_11,
                kind: ForbiddenMacroKind::MacroRules,
            },
        }, ..
    } if *macro_name == name)).count()
}

#[test]
fn serial_and_batched_calls_follow_the_package_across_file_suffixes() {
    const ROOT: &str = "#![no_core]\nmod first; mod second;";
    const CHILD: &str = "macro_rules! make { () => { pub struct Made; } } make!();";
    let texts = Texts(&[&[
        ("/k/lib.rs", ROOT), ("/k/lib.bl", ROOT),
        ("/k/first.rs", CHILD), ("/k/second.bl", CHILD),
    ]]);
    for root in ["/k/lib.rs", "/k/lib.bl"] {
        for (std, denied) in [(StdIs::Rust, false), (StdIs::Bstd(Blaze2026_11), true)] {
            let frame = super::SyncFrame::new();
            let bump = frame.bump();
            let krate = caller(root, std);
            let prepares = Prepares::new_in(bump);
            // Independent modules make both calls ready in one wave. Serial.map also
            // exercises the ParHost dispatch deterministically with two workers enabled.
            for opts in [ResolveOpts::default(), ResolveOpts { parallel_bump: Some(bump), par_workers: 2, write_inner: true }] {
                let solved = resolve_crate_verified_with(&krate, &[], Sysroot::default(), &texts, 0, &Serial, prepares, opts, bump)
                    .expect("solve both child modules");
                let c = solved.names;
                let made = c.done.values().flat_map(|d| d.scope.0.bindings.iter())
                    .filter(|b| b.ns == Namespace::Types && b.name == "Made").count();
                assert_eq!(made, if denied { 0 } else { 2 }, "{root}: {:?}", c.notes);
                assert_eq!(refusals(&c.notes, "make"), if denied { 2 } else { 0 }, "{root}: {:?}", c.notes);
            }
        }
    }
}

#[test]
fn expression_only_block_calls_still_obey_macro_policy() {
    static FILES: Texts = Texts(&[&[("/k/lib.rs", "#![no_core]\nmacro_rules! m { () => { 1 } } fn f() { struct Local; m!(); }")]]);
    let names = resolved(&[caller("/k/lib.rs", StdIs::Bstd(Blaze2026_11))], &FILES);
    assert_eq!(refusals(names.notes(0), "m"), 1, "{:?}", names.notes(0));
}

#[test]
fn body_lookup_cannot_reuse_a_dependency_definition_across_callers() {
    use blaze_zir::body::by_name::{MacroNames, NoMacro, PathAt};
    use blaze_zir::body::expand::MacroLookupError;

    static FILES: Texts = Texts(&[
        &[("/rust/lib.rs", "#![no_core]")],
        &[("/blaze/lib.rs", "#![no_core]")],
        &[("/dep/lib.rs", "#![no_core]\n#[macro_export] macro_rules! make { () => { 1 } }")],
    ]);
    let mut rust = input("rust", "/rust/lib.rs", &[("dep", 2)]);
    rust.edition = Edition::E2024;
    rust.implicit.prelude = Prelude::Rust(edition::Edition::Edition2024);
    let blaze = CrateInput { deps: &[("dep", 2)], ..caller("/blaze/lib.rs", StdIs::Bstd(Blaze2026_11)) };
    let names = resolved(&[rust, blaze, input("dep", "/dep/lib.rs", &[])], &FILES);
    let bump = super::SyncFrame::leaked();
    let prepared = Prepares::new_in(bump);
    let scope = |i| crate::body_macros::Scoped { names: &names, module: names.root(i), prepared: Some(prepared) };
    assert!(scope(0).resolve("dep::make", PathAt::default(), blaze_expand::ProcKind::FnLike, bump.alloc()).is_ok());
    assert!(!prepared.is_empty());
    assert!(matches!(
        scope(1).resolve("dep::make", PathAt::default(), blaze_expand::ProcKind::FnLike, bump.alloc()),
        Err(NoMacro::Names(MacroLookupError::Refused { category: "MacrosForbiddenInBlazeEdition", .. }))
    ));
}

#[test]
fn attribute_expansion_respects_a_lower_crate_limit() {
    static FILES: Texts = Texts(&[&[("/k/lib.rs", "#![no_core]\n#![recursion_limit = \"1\"]\n\
        macro_rules! outer { () => { inner!() } }\n\
        macro_rules! inner { () => { \"symbol\" } }\n\
        unsafe extern \"C\" { #[link_name = outer!()] fn f(); }")]]);
    let names = resolved(&[caller("/k/lib.rs", StdIs::Rust)], &FILES);
    let value = names.krate(0).values.first().expect("link_name row").value;
    assert_eq!(value.expect_err("second call exceeds the crate limit").why, crate::attr_values::ValueWhy::TooDeep { mac: "inner" });

    static GENERATED: Texts = Texts(&[&[("/k/lib.rs", "#![no_core]\n#![recursion_limit = \"1\"]\n\
        macro_rules! symbol { () => { \"external_symbol\" } }\n\
        macro_rules! declare { () => { unsafe extern \"C\" { #[link_name = symbol!()] fn f(); } } }\n\
        declare!();")]]);
    let names = resolved(&[caller("/k/lib.rs", StdIs::Rust)], &GENERATED);
    let value = names.krate(0).values.first().expect("generated link_name row").value;
    assert_eq!(value.expect_err("declaration used the only expansion").why, crate::attr_values::ValueWhy::TooDeep { mac: "symbol" });
}

#[test]
fn eager_input_counts_the_enclosing_builtin() {
    static FILES: Texts = Texts(&[&[
        ("/k/lib.rs", "#![no_core]\n#![recursion_limit = \"1\"]\n\
            #[rustc_builtin_macro] macro_rules! include { () => {} }\n\
            include!(concat!(\"defs\", \".rs\"));"),
        ("/k/defs.rs", "pub struct FromFile;"),
    ]]);
    let names = resolved(&[caller("/k/lib.rs", StdIs::Rust)], &FILES);
    assert!(names.notes(0).iter().any(|note| matches!(note, NamesNote::Expand {
        note: ExpandNote::Eager { macro_name: "include", nested: "concat", why: crate::resolve::EagerRefusal::TooDeep }, ..
    })));
}

#[test]
fn include_cannot_introduce_a_forbidden_definition() {
    static FILES: Texts = Texts(&[&[
        ("/k/lib.rs", "#![no_core]\n#[rustc_builtin_macro] macro_rules! include { () => {} } include!(\"defs.bl\");"),
        ("/k/defs.bl", "macro_rules! included { () => {} } pub struct FromFile;"),
    ]]);
    for (std, denied) in [(StdIs::Rust, false), (StdIs::Bstd(Blaze2026_11), true)] {
        let names = resolved(&[caller("/k/lib.rs", std)], &FILES);
        assert_eq!(refusals(names.notes(0), "include"), usize::from(denied), "{:?}", names.notes(0));
        let root = names.krate(0);
        assert_eq!(root.done[&root.root].scope.0.bindings.iter().any(|b| b.name == "FromFile"), !denied);
    }
}

#[test]
fn attribute_value_host_keeps_the_edition_through_script_outputs() {
    use crate::attr_values::ValueWhy;

    static FILES: Texts = Texts(&[&[("/k/lib.bl", "#![no_core]\n\
        macro_rules! symbol { () => { \"external_symbol\" } }\n\
        unsafe extern \"C\" { #[link_name = symbol!()] fn f(); }")]]);
    for std in [StdIs::Rust, StdIs::Bstd(Blaze2026_11)] {
        let krate = caller("/k/lib.bl", std);
        #[cfg(feature = "build-script")]
        let krate = {
            use blaze_build_script::outputs::{Outputs, OutputsRef};
            use blaze_own::Alloc;
            let out = Outputs::new_in("/out", Alloc::global());
            let mut bytes = crate::guarded::guard(blaze_own::cap::Vec::new(), Alloc::global());
            with alloc = Alloc::global() { out.encode(&mut bytes.0); }
            let data = super::SyncFrame::leaked().alloc_slice_copy(bytes.0.as_slice());
            CrateInput { script: Some(OutputsRef::open(data).expect("script outputs")), ..krate }
        };
        let names = resolved(&[krate], &FILES);
        let value = names.krate(0).values.first().expect("link_name row").value;
        match std {
            StdIs::Rust => assert_eq!(value, Ok("external_symbol")),
            StdIs::Bstd(edition) => assert_eq!(value.expect_err("forbidden macro").why, ValueWhy::Expand {
                mac: "symbol",
                error: ExpandError::MacrosForbiddenInBlazeEdition { edition, kind: ForbiddenMacroKind::MacroRules },
            }),
        }
    }
}
