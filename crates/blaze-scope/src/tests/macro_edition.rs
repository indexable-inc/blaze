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

fn wildcard_refusal(names: &crate::resolve::Names<'_>, source: &str, edition: edition::BlazeEdition) -> blaze_id::ItemKey {
    use crate::task::LowerNoteKind;
    use blaze_surface::ScopeError;

    let notes = names.notes(0);
    let [NamesNote::Lower(note)] = notes else { panic!("expected one glob refusal, got {notes:?}") };
    assert_eq!(note.kind, LowerNoteKind::WildcardImport { file: "/k/lib.rs", edition });
    assert_eq!(note.what, "foo::*");
    assert_eq!(note.at.file, 0);
    let Ok(offset) = usize::try_from(note.at.offset) else { panic!("invalid glob offset") };
    assert_eq!(Some(offset), source.find("use foo"));

    let mut errors = names.krate(0).done.iter().flat_map(|(module, done)| {
        done.scope.0.errors.iter().map(move |error| (*module, error))
    });
    let Some((module, ScopeError::Import { path, segment: 1, .. })) = errors.next() else {
        panic!("the unused glob must fail resolution at the star");
    };
    assert!(path.segments.iter().copied().eq(["foo", "*"]));
    assert!(errors.next().is_none(), "unexpected additional scope error");
    module
}

#[test]
fn wildcard_imports_follow_the_package_and_report_the_source_tree() {
    use crate::names::Written;
    use blaze_surface::PathKind;

    const SOURCE: &str = "#![no_core]\n#![feature(cfg_version)]\nmod foo { pub struct Found; }\nuse foo::*;";
    static FILES: Texts = Texts(&[&[("/k/lib.rs", SOURCE)]]);
    for krate in [
        input("caller", "/k/lib.rs", &[]),
        caller("/k/lib.rs", StdIs::Rust),
        caller("/k/lib.rs", StdIs::Bstd(Blaze2026_11)),
        caller("/k/lib.rs", StdIs::Bstd(edition::BlazeEdition::Blaze2027)),
    ] {
        let names = resolved(&[krate], &FILES);
        let imported = names.item_at(
            names.root(0),
            Namespace::Types,
            Written { kind: PathKind::Plain, segments: &["Found"] },
            blaze_own::Alloc::global(),
        );
        let notes = names.notes(0);
        match krate.implicit.std {
            StdIs::Rust => {
                assert!(notes.is_empty(), "{notes:?}");
                assert!(names.krate(0).done.values().all(|d| d.scope.0.errors.is_empty()));
                assert!(imported.is_ok());
            }
            StdIs::Bstd(edition) => {
                assert!(imported.is_err());
                assert_eq!(wildcard_refusal(&names, SOURCE, edition), names.root(0));
            }
        }
    }
}

#[test]
fn unused_block_glob_fails_without_rejecting_the_synthetic_lexical_glob() {
    use crate::names::{World, Written};
    use blaze_surface::PathKind;

    const ONLY: &str = "#![no_core]\nmod foo { pub struct Found; }\nfn f() { use foo::*; }";
    const LOCAL: &str = "#![no_core]\nstruct Outer; mod foo { pub struct Found; }\nfn f() { struct Local; use foo::*; }";
    static FIRST: Texts = Texts(&[&[("/k/lib.rs", ONLY)]]);
    static SECOND: Texts = Texts(&[&[("/k/lib.rs", LOCAL)]]);
    for (source, files) in [(ONLY, &FIRST), (LOCAL, &SECOND)] {
        let names = resolved(&[caller("/k/lib.rs", StdIs::Bstd(Blaze2026_11))], files);
        let block = wildcard_refusal(&names, source, Blaze2026_11);
        // A use-only block has no module of its own. Its enclosing
        // module owns the refusal, at the original statement's location.
        assert_eq!(World::<&'static str>::anonymous(&names, block), source == LOCAL);
        let bound = |name: &str| names.item_at(
            block, Namespace::Types, Written { kind: PathKind::Plain, segments: &[name] }, blaze_own::Alloc::global(),
        ).is_ok();
        assert!(!bound("Found"));
        if source == LOCAL {
            assert!(bound("Local"));
            assert!(bound("Outer"), "the block inherits its surrounding scope");
        }
    }
}

#[test]
fn const_expression_blocks_reject_local_globs() {
    const ALIAS: &str = "#![no_core]\nmod foo {} type A = [u8; { use foo::*; 1 }];";
    const ENUM: &str = "#![no_core]\nmod foo {} enum E { A = { use foo::*; 1 } }";
    static FIRST: Texts = Texts(&[&[("/k/lib.rs", ALIAS)]]);
    static SECOND: Texts = Texts(&[&[("/k/lib.rs", ENUM)]]);
    for (source, files) in [(ALIAS, &FIRST), (ENUM, &SECOND)] {
        let names = resolved(&[caller("/k/lib.rs", StdIs::Bstd(Blaze2026_11))], files);
        assert_eq!(wildcard_refusal(&names, source, Blaze2026_11), names.root(0));
    }
}

#[test]
fn incomplete_wildcard_scan_fails_resolution() {
    use crate::task::LowerNoteKind;
    use blaze_surface::ScopeError;

    // Balanced input beyond the nested scanner's delimiter budget.
    let bump = super::SyncFrame::leaked();
    let source: &str = bump.alloc_str(&std::format!(
        "#![no_core]\nmod foo {{}} fn f() {{ use foo::*; {}1{}; }}",
        "(".repeat(1025), ")".repeat(1025),
    ));
    let files: &[(&str, &str)] = bump.alloc_slice_copy(&[("/k/lib.rs", source)]);
    let texts = bump.alloc_val(Texts(bump.alloc_slice_copy(&[files])));
    let names = resolved(&[caller("/k/lib.rs", StdIs::Bstd(Blaze2026_11))], texts);
    assert!(names.notes(0).iter().any(|note| matches!(note, NamesNote::Lower(n)
        if n.kind == LowerNoteKind::ItemNotRead && n.what.contains("wildcard imports"))));
    assert!(names.krate(0).done.values().any(|d| d.scope.0.errors.iter().any(|error|
        matches!(error, ScopeError::Import { path, .. } if path.segments.iter().copied().eq(["*"]))
    )));
}

#[test]
fn disabled_local_wildcards_and_generated_lexical_edges_are_not_refusals() {
    static FILES: Texts = Texts(&[&[("/k/lib.rs", "#![no_core]
        fn f() {
            #[cfg(nothing)] { use foo::*; }
            #[cfg(nothing)] use bar::*;
        }
        fn g() { struct Local; }
    ")]]);
    let names = resolved(&[caller("/k/lib.rs", StdIs::Bstd(Blaze2026_11))], &FILES);
    assert!(names.notes(0).is_empty(), "{:?}", names.notes(0));
    assert!(names.krate(0).done.values().all(|d| d.scope.0.errors.is_empty()));
}

#[test]
fn prelude_globs_and_named_siblings_survive_a_nested_glob_refusal() {
    use crate::task::LowerNoteKind;

    static FILES: Texts = Texts(&[&[("/k/lib.rs", "#![no_core]
        mod p { pub struct InPrelude; }
        #[prelude_import] use p::*;
        mod foo { pub struct Named; pub mod nested { pub struct Hidden; } }
        use foo::{Named, nested::*};
        use InPrelude as FromPrelude;
    ")]]);
    let names = resolved(&[caller("/k/lib.rs", StdIs::Bstd(Blaze2026_11))], &FILES);
    let notes = names.notes(0);
    let [NamesNote::Lower(note)] = notes else { panic!("expected one glob refusal, got {notes:?}") };
    assert!(matches!(note.kind, LowerNoteKind::WildcardImport { .. }));
    assert_eq!(note.what, "foo::{Named, nested::*}");
    let Some(root) = names.krate(0).done.get(&names.root(0)) else { panic!("missing root scope") };
    let bound = |name: &str| root.scope.0.bindings.iter().any(|b| b.ns == Namespace::Types && b.name == name);
    assert!(bound("Named"));
    assert!(bound("FromPrelude"));
    assert!(!bound("Hidden"));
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
fn blaze_bodies_reuse_only_sysroot_macros_prepared_by_rust() {
    use crate::graph::CrateId;
    use crate::resolve::resolve_crates;
    use blaze_expand::{
        Call, CallSite, ExpandCx, Expanded, HostAsk, HostError, HostWhy, IncludeAs, Included,
        MacroDefinition, Place, PlaceOf, ProcCall, ProcKind, Produced, TokenStream, expand, expand_prepared,
    };
    use blaze_own::Alloc;
    use blaze_zir::body::by_name::{MacroNames, NoMacro, PathAt, Resolved};
    use blaze_zir::body::expand::MacroLookupError;

    // No sysroot lookup on the host. Expansion must see the cached definition's flag.
    struct Blaze;
    impl ExpandCx for Blaze {
        fn blaze_edition(&self) -> Option<edition::BlazeEdition> { Some(Blaze2026_11) }
        fn env(&self, _: &str) -> Result<Option<&str>, HostError> {
            Err(HostError { ask: HostAsk::Env, why: HostWhy::Refused })
        }
        fn cfg(&self, _: &TokenStream<'_>) -> Result<bool, HostError> {
            Err(HostError { ask: HostAsk::Cfg, why: HostWhy::Refused })
        }
        fn include(&self, _: &str, _: IncludeAs) -> Result<Included<'_>, HostError> {
            Err(HostError { ask: HostAsk::Include, why: HostWhy::Refused })
        }
        fn place(&self, _: PlaceOf) -> Result<Place<'_>, HostError> {
            Err(HostError { ask: HostAsk::Place, why: HostWhy::Refused })
        }
        fn run_proc_macro<'a>(&self, _: &MacroDefinition<'_>, _: ProcCall<'_>, _: Alloc<'a>) -> Result<Produced<'a>, HostError> {
            Err(HostError { ask: HostAsk::ProcMacro, why: HostWhy::Refused })
        }
    }

    static FILES: Texts = Texts(&[
        &[("/rust/lib.rs", "#![no_core]")],
        &[("/blaze/lib.rs", "#![no_core]")],
        &[("/dep/lib.rs", "#![no_core]\n#[macro_export] macro_rules! make { () => { 1 } }")],
        &[("/core/lib.rs", "#![no_core]\n#[macro_export] macro_rules! make { () => { 2 } }")],
    ]);
    const DEPS: &[(&str, usize)] = &[("dep", 2), ("lib", 3)];
    let mut rust = input("rust", "/rust/lib.rs", DEPS);
    rust.edition = Edition::E2024;
    rust.implicit.prelude = Prelude::Rust(edition::Edition::Edition2024);
    let blaze = CrateInput { deps: DEPS, ..caller("/blaze/lib.rs", StdIs::Bstd(Blaze2026_11)) };
    let crates = [rust, blaze, input("dep", "/dep/lib.rs", &[]), input("core", "/core/lib.rs", &[])];
    let sysroot = Sysroot { core: Some(CrateId(3)), ..Sysroot::default() };
    let bump = super::SyncFrame::leaked();
    let Ok(names) = resolve_crates(&crates, sysroot, &FILES, &Serial, bump) else { panic!("resolve body callers") };
    let prepared = Prepares::new_in(bump);
    let scope = |i| crate::body_macros::Scoped { names: &names, module: names.root(i), prepared: Some(prepared) };
    let lookup = |i, path: &str| scope(i).resolve(path, PathAt::default(), ProcKind::FnLike, bump.alloc());
    let Ok(Resolved::Prepared(user)) = lookup(0, "dep::make") else { panic!("Rust must prepare the user macro") };
    let Ok(Resolved::Prepared(library)) = lookup(0, "lib::make") else { panic!("Rust must prepare the core macro") };
    assert!(!user.def().is_library_macro());
    assert!(library.def().is_library_macro());
    let Ok(Resolved::Prepared(hit)) = lookup(1, "lib::make") else { panic!("Blaze must reuse the core macro") };
    assert!(core::ptr::eq(hit, library));
    let args = TokenStream::new_in(bump.alloc());
    let call = Call::fn_like(&args, CallSite::root(Edition::E2024));
    assert!(matches!(expand_prepared(hit, &call, &Blaze, bump.alloc()), Ok(Expanded::Expansion(exp))
        if exp.tokens.len() == 1 && exp.tokens.text_at(0) == "2" && exp.diagnostics.is_empty()));
    assert!(matches!(
        lookup(1, "dep::make"),
        Err(NoMacro::Names(MacroLookupError::Refused { category: "MacrosForbiddenInBlazeEdition", .. }))
    ));

    // Rust first saw the same crate as an ordinary dependency in a graph without a sysroot.
    let ordinary = resolved(&crates, &FILES);
    let shared = Prepares::new_in(bump);
    let before = crate::body_macros::Scoped { names: &ordinary, module: ordinary.root(0), prepared: Some(shared) };
    let Ok(Resolved::Prepared(unmarked)) = before.resolve("lib::make", PathAt::default(), ProcKind::FnLike, bump.alloc())
        else { panic!("Rust must prepare the ordinary dependency") };
    assert!(!unmarked.def().is_library_macro());
    let after = crate::body_macros::Scoped { names: &names, module: names.root(1), prepared: Some(shared) };
    let Ok(Resolved::Def(def)) = after.resolve("lib::make", PathAt::default(), ProcKind::FnLike, bump.alloc())
        else { panic!("Blaze must rebuild the unmarked core definition") };
    assert!(def.is_library_macro());
    assert!(matches!(expand(&def, &call, &Blaze, bump.alloc()), Ok(Expanded::Expansion(exp))
        if exp.tokens.len() == 1 && exp.tokens.text_at(0) == "2" && exp.diagnostics.is_empty()));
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
