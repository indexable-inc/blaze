//! Exercise the same name resolution, signature passes and body checker as the binary.
//! The core crate, optional caller and minimal sysroot manifest live in memory.
use blaze_build::layout::Layouts;
use blaze_consteval::{Codes, ConstWorld, FnKind};
use blaze_id::{ContentId, CrateItemKey};
use blaze_scope::graph::{CrateId, Sysroot};
use blaze_scope::resolve::{CrateInput, SourceTexts, resolve_crates};
use blaze_scope::task::Serial;
use blaze_ty::effect_ty::{EffectRow, EffectSet};
use blaze_typeck::{ItemKey, Name, PortableTys};
use blaze_unit_graph::{Implicit, Prelude, StdIs};
use edition::BlazeEdition;

use super::{BootstrapWorld, CodeCrate, ConstPurityVerdict, ConstUsingCaps, LoweredFnSig, WorldLayoutFacts};
use crate::error::BootstrapError;
use crate::graph::ExtraCrateEnvs;
use crate::guarded::Buffer;
use crate::scope::BodyLocations;
use crate::{must_ok, must_some};

#[cfg(test)]
mod arguments;
#[cfg(test)]
mod pointer_macros;
#[cfg(test)]
mod residual;

const BLAZE: BlazeEdition = BlazeEdition::Blaze2026_11;
const ROOT: &str = "/core/lib.bl";

struct Source {
    core: &'static str,
    caller: Option<&'static str>,
}

impl<'a> SourceTexts<'a> for Source {
    fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
        if krate == 0 && path == ROOT {
            Some(self.core)
        } else if krate == 1 && path == "/caller/lib.rs" {
            self.caller
        } else {
            None
        }
    }
}

fn implicit(blaze: bool) -> Implicit {
    let (std, prelude) = if blaze {
        (StdIs::Bstd(BLAZE), Prelude::Blaze(BLAZE))
    } else {
        (StdIs::Rust, Prelude::Rust(edition::Edition::Edition2024))
    };
    Implicit { std, prelude, proc_macro: false, entry: false }
}

// UnitCrates builds the feature-dependent fields of CrateInput. Its sysroot
// lookup needs all five library roles even for a graph with no workspace units.
fn fixture_manifest(triple: &str, core_edition: &'static str, alloc: blaze_own::Alloc<'_>) -> blaze_own::cap::Vec<u8> {
    use blaze_toolchain::record::{CrateIn, TargetIn, UnitIn, write};
    use blaze_toolchain::{ImplicitSysroot, Role, UnitKind};

    let library = |name: &'static str, role, digest| CrateIn {
        name, version: "0.0.0", edition: if role == Role::Core { core_edition } else { "2024" },
        lib: name, root: "src/lib.rs", dir: name,
        role, pack_kind: 3, pack_len: 1, pack: [digest; 32],
    };
    let crates = [
        library("core", Role::Core, 1),
        library("alloc", Role::Alloc, 2),
        library("std", Role::Std, 3),
        library("proc_macro", Role::ProcMacro, 4),
        library("bstd", Role::Bstd, 5),
    ];
    let units = [0, 1, 2, 3, 4].map(|krate| UnitIn {
        krate, kind: UnitKind::Lib, for_host: false, root: "src/lib.rs",
        features: &[], deps: &[], sysroot: ImplicitSysroot::None,
    });
    let target = TargetIn { triple, units: &units, cfg: &[] };
    must_ok(write(&crates, &[target], alloc), "write fixture manifest")
}

fn with_fixture_units(
    core_edition: &'static str,
    inspect: impl for<'a> FnOnce(&'a blaze_scope::units::UnitCrates<'a>, blaze_own::Bump<'a>),
) {
    use blaze_manifest::lock::Lock;
    use blaze_own::{DropWith, LinearGuard};
    use blaze_scope::units::unit_crates;
    use blaze_toolchain::ToolchainView;
    use blaze_unit_graph::{Resolver, UnitGraph, scratch};

    let arena = blaze_own::HeapArena::new();
    let bump = arena.bump();
    let alloc = bump.alloc();
    let triple = "aarch64-apple-darwin";
    let bytes = LinearGuard::new(fixture_manifest(triple, core_edition, alloc), |v| v.drop_with(alloc));
    let id = ToolchainView::id_of_bytes(bytes.as_slice());
    let manifest = must_ok(ToolchainView::open(bytes.as_slice(), id), "open fixture manifest");
    let lock = must_ok(Lock::read(b"version = 4\n", alloc), "read fixture lock");
    let graph = UnitGraph {
        units: scratch(alloc), resolver: Resolver::V3, meta: scratch(alloc), left_out: scratch(alloc),
    };
    let units = must_ok(unit_crates(&graph, &lock, &[], manifest, triple, alloc), "build fixture units");
    inspect(&units, bump);
}

#[test]
fn workspace_directory_import_follows_manifest_edition() {
    use blaze_scope::resolve::Unread;
    use blaze_surface::Namespace;

    struct Files;

    impl<'a> SourceTexts<'a> for Files {
        fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
            [
                (0, "/toolchain/0/core/src/lib.rs", "#![no_core]\nuse helper::answer;"),
                (0, "/toolchain/0/core/src/helper.rs", "pub fn answer() -> u32 { 42 }"),
                (1, "/toolchain/1/alloc/src/lib.rs", "#![no_core]"),
            ].into_iter().find_map(|(index, file, text)| ((index, file) == (krate, path)).then_some(text))
        }

        fn dir_modules(&self, krate: usize, root: &str) -> Result<Option<&'a [&'a str]>, Unread<'a>> {
            assert_eq!((krate, root), (0, "/toolchain/0/core/src/lib.rs"));
            Ok(Some(&["src/helper.rs"]))
        }
    }

    for edition in ["2024", BLAZE.manifest(), BlazeEdition::Blaze2027.manifest()] {
        with_fixture_units(edition, |units, bump| {
            let names = must_ok(crate::scope::resolve_workspace(units, &Files, &Serial, bump), "resolve workspace");
            let root = names.root(0);
            let helper = must_ok(names.try_lookup(root, Namespace::Types, "helper"), "lookup helper");
            let imported = must_ok(names.try_lookup(root, Namespace::Values, "answer"), "lookup import");
            if edition == "2024" {
                assert!(helper.is_none());
                assert!(imported.is_none());
            } else {
                assert!(names.krate(0).done.iter().all(|(_, done)| done.scope.as_ref().errors.is_empty()));
                let module = must_some(helper, "implicit module").def.key;
                let answer = must_ok(names.try_lookup(module, Namespace::Values, "answer"), "lookup function");
                assert_eq!(must_some(imported, "import").def.key, must_some(answer, "function").def.key);
            }
        });
    }
}

fn lower(
    source: &'static str,
    blaze: bool,
    caller: Option<&'static str>,
    inspect: impl FnOnce(Result<BootstrapWorld<'_, '_>, BootstrapError<'_>>),
) {
    with_fixture_units("2024", |units, bump| {
        let core = must_some(units.inputs().first().copied(), "fixture core");
        lower_in(core, bump, source, blaze, caller, inspect);
    });
}

fn lower_in<'a>(
    core: CrateInput<'a>,
    bump: blaze_own::Bump<'a>,
    source: &'static str,
    blaze: bool,
    caller: Option<&'static str>,
    inspect: impl FnOnce(Result<BootstrapWorld<'_, '_>, BootstrapError<'_>>),
) {
    let alloc = bump.alloc();
    let sources = Source { core: source, caller };
    let extra = ExtraCrateEnvs { by_crate: &[] };
    // The .bl suffix enables syntax independently of the edition's semantic defaults.
    let input = CrateInput {
        key: CrateItemKey(ContentId::of("bootstrap test core", source.as_bytes())),
        implicit: implicit(blaze),
        root: ROOT,
        shown_from: "/core",
        cfg: &[],
        ..core
    };
    let mut inputs = Buffer::new_in(alloc);
    inputs.push(input);
    if let Some(text) = caller {
        inputs.push(CrateInput {
            name: "caller",
            key: CrateItemKey(ContentId::of("bootstrap test caller", text.as_bytes())),
            root: "/caller/lib.rs",
            shown_from: "/caller",
            implicit: implicit(!blaze),
            deps: &[("core", 0)],
            ..input
        });
    }
    let sysroot = Sysroot { core: Some(CrateId(0)), ..Sysroot::default() };
    let resolved = must_ok(resolve_crates(&inputs, sysroot, &sources, &Serial, bump), "resolve fixture");
    let names = bump.alloc_val(resolved);
    let mut locations = BodyLocations::new(names);
    let mut code = Buffer::new_in(alloc);
    for krate in names.crates().iter() {
        must_ok(locations.index_files(krate), "index fixture");
        code.push(CodeCrate::new(krate.key.0, alloc));
    }
    let linked = Buffer::from_elem_in(true, inputs.len(), alloc);
    inspect(BootstrapWorld::from_linked(
        names, usize::from(caller.is_some()), &sources, &extra, bump, alloc, locations, &linked, code,
    ));
}

fn with_world(source: &'static str, blaze: bool, inspect: impl FnOnce(&mut BootstrapWorld<'_, '_>)) {
    lower(source, blaze, None, |result| {
        let mut world = must_ok(result, "lower fixture");
        inspect(&mut world);
    });
}

fn item(world: &BootstrapWorld<'_, '_>, name: &str) -> ItemKey {
    let found = world.items.iter().find_map(|(&key, info)| (info.name == Some(name)).then_some(key));
    must_some(found, name)
}

fn signature<'w, 'n>(world: &'w BootstrapWorld<'_, 'n>, name: &str) -> &'w LoweredFnSig<'n> {
    must_some(world.fn_sigs.get(&item(world, name)), name)
}

fn check<'n>(world: &mut BootstrapWorld<'_, 'n>, name: &str) -> Result<(), BootstrapError<'n>> {
    let key = item(world, name);
    let mut ground = PortableTys::new_in(world.alloc);
    let mut layouts = Layouts::new_in(world.alloc);
    let mut codes = Codes::new_in(world.alloc);
    world.ensure_body_checked(key, &mut ground, &mut layouts, &mut codes)
}

#[test]
fn const_checker_uses_the_callers_crate_edition() {
    let caller = "#![no_core]\nconst fn probe() { core::target() }";
    lower("#![no_core]\npub fn target() / {} {}", false, Some(caller), |result| {
        let mut world = must_ok(result, "lower Rust callee");
        must_ok(check(&mut world, "probe"), "Blaze caller accepts a pure Rust function");
        let facts = WorldLayoutFacts::new(&world, world.alloc);
        assert_eq!(
            facts.call_purity(item(&world, "probe"), item(&world, "target")),
            Some(ConstPurityVerdict::AllowedByPurity)
        );
    });
    lower("#![no_core]\npub fn target() {}", true, Some(caller), |result| {
        let mut world = must_ok(result, "lower Blaze callee");
        let Err(BootstrapError::Typeck(message)) = check(&mut world, "probe") else {
            panic!("expected a legacy const diagnostic")
        };
        assert!(message.as_str().contains("NonConstCall"), "{message}");
    });
}

#[test]
fn call_metadata_is_gated_for_the_whole_linked_world() {
    let ordinary = "#![no_core]\npub fn target(value: u8) {}";
    with_world(ordinary, false, |world| {
        assert!(world.call_metadata(item(world, "target")).is_none());
        assert!(signature(world, "target").params.is_none());
    });
    let assert_labels = |world: &BootstrapWorld<'_, '_>| {
        let sig = must_some(world.call_metadata(item(world, "target")), "target metadata");
        let labels = must_some(sig.params.as_ref(), "target labels");
        assert_eq!(labels.names.as_slice(), &[Some(Name::of("value"))]);
        assert_eq!(labels.positional_opt_out.as_slice(), &[false]);
        assert_eq!(sig.effects, EffectRow::concrete(EffectSet::HOST_ALL));
        assert_eq!(sig.const_caps(), Some(ConstUsingCaps::EMPTY));
    };
    lower(ordinary, false, Some("#![no_core]\nfn probe() {}"), |result| {
        assert_labels(&must_ok(result, "link Blaze caller"));
    });
    for source in [
        "#![no_core]\nfn target(value: u8) {} #[blaze::pure] fn marked() {}",
        "#![no_core]\nfn target(value: u8) {} fn marked() / {panic} {}",
        "#![no_core]\nfn target(value: u8) {} fn marked() / e {}",
        "#![no_core]\nfn target(value: u8) {} fn marked() using () {}",
        "#![no_core]\nfn target(value: u8) {} type Alloc = u8; fn marked() using (alloc) {}",
        "#![no_core]\nfn target(value: u8) {} type Quiet = fn() / {};",
        "#![no_core]\nfn target(value: u8) {} const MARKED: fn() / {} = || {};",
    ] {
        with_world(source, false, |world| assert_labels(world));
    }
}

#[test]
fn legacy_rows_preserve_authority_for_blaze_callers() {
    with_world("#![no_core]
        fn ordinary() {}
        fn scratch() / {alloc} {}
        fn host() / {fs, net} {}
        #[blaze::nopanic] fn bounded() / {panic, block} {}
        #[blaze::pure] fn marked() {}
        fn wait() / {suspend} {}
        const fn open() / e {}
    ", false, |world| {
        let ordinary = signature(world, "ordinary");
        assert_eq!(ordinary.effects, EffectRow::concrete(EffectSet::HOST_ALL));
        assert_eq!(ordinary.using_caps, ConstUsingCaps::EMPTY);
        let scratch = signature(world, "scratch");
        assert_eq!(scratch.using_caps, ConstUsingCaps::ALLOC);
        assert_eq!(scratch.call_purity(None), Some(ConstPurityVerdict::RejectedLegacyNotConst));
        assert_eq!(scratch.call_purity(Some(BLAZE)), Some(ConstPurityVerdict::AllowedByPurity));
        assert_eq!(signature(world, "host").using_caps, ConstUsingCaps::FS.union(ConstUsingCaps::NET));
        assert_eq!(signature(world, "bounded").effects, EffectRow::concrete(EffectSet::BLOCK));
        assert_eq!(signature(world, "marked").effects, EffectRow::concrete(EffectSet::PURE_BOUND));
        for name in ["ordinary", "host", "wait"] {
            assert!(matches!(
                signature(world, name).call_purity(Some(BLAZE)),
                Some(ConstPurityVerdict::RejectedImpure { .. })
            ));
        }
        let open = signature(world, "open");
        assert_eq!(open.call_purity(Some(BLAZE)), None);
        assert_eq!(open.call_purity(None), Some(ConstPurityVerdict::AllowedByConstFn));
    });
}

#[test]
fn blaze_defaults_do_not_grant_legacy_or_unsafe_calls() {
    with_world("#![no_core]
        type Alloc = u8;
        fn safe_call() {}
        fn scratch() using (alloc) {}
        unsafe fn unchecked() {}
        const unsafe fn checked() {}
    ", true, |world| {
        let safe = signature(world, "safe_call");
        assert_eq!(safe.effects, EffectRow::PURE);
        assert_eq!(safe.call_purity(None), Some(ConstPurityVerdict::RejectedLegacyNotConst));
        assert_eq!(safe.call_purity(Some(BLAZE)), Some(ConstPurityVerdict::AllowedByPurity));
        assert_eq!(signature(world, "scratch").using_caps, ConstUsingCaps::ALLOC);
        assert_eq!(signature(world, "unchecked").call_purity(Some(BLAZE)), None);
        assert_eq!(
            signature(world, "checked").call_purity(Some(BLAZE)),
            Some(ConstPurityVerdict::AllowedByPurity)
        );
    });
}

#[test]
fn intrinsic_fallback_and_panic_use_declarations() {
    with_world(r#"#![no_core]
        #[rustc_intrinsic] const fn future_builtin() {}
        #[rustc_intrinsic] fn other_builtin();
        #[lang = "panic_const_add_overflow"] fn renamed() {}
        fn panic_fmt() {}
    "#, false, |world| {
        assert!(matches!(world.const_kind(item(world, "future_builtin")), FnKind::Const));
        assert!(matches!(world.const_kind(item(world, "other_builtin")), FnKind::UnknownIntrinsic));
        assert!(matches!(world.const_kind(item(world, "renamed")), FnKind::Panic));
        assert!(matches!(world.const_kind(item(world, "panic_fmt")), FnKind::NotConst));
    });
}

#[test]
fn pointer_bounds_follow_input_slots() {
    with_world("#![no_core]
        type Callback<T = fn() / {block}> = T;
        type Handler = pure fn();
        fn apply(x: u8, f: pure fn(), g: fn() / {panic}, h: fn()) {}
        fn aliases(f: Callback, g: Callback<fn() / {panic}>, h: Callback<fn()>, k: Handler) {}
    ", false, |world| {
        let sig = signature(world, "apply");
        assert_eq!(sig.fn_ptr_effects.as_slice(), &[(1, EffectSet::PURE), (2, EffectSet::PANIC)]);
        let aliases = signature(world, "aliases");
        assert_eq!(aliases.fn_ptr_effects.as_slice(), &[
            (0, EffectSet::BLOCK), (1, EffectSet::PANIC), (3, EffectSet::PURE),
        ]);
    });
}

#[test]
fn async_trait_declaration_is_denied_before_future_lookup() {
    lower("#![no_core]\ntrait Task { async fn poll(); }", true, None, |result| {
        let Err(BootstrapError::Front(message)) = result else { panic!("expected async diagnostic") };
        assert!(message.as_str().contains(blaze_typeck::DiagCode::BlazeEditionAsyncDenied.code()));
    });
}

#[test]
fn unstable_const_calls_use_the_enclosing_function() {
    with_world(r#"#![no_core]
        #[rustc_const_unstable(feature = "unstable_f", issue = "1", implied_by = "umbrella")]
        const fn restricted() {}
        const fn denied() { restricted() }
        #[rustc_allow_const_fn_unstable(umbrella)]
        const fn permitted() { restricted() }
    "#, false, |world| {
        let restricted = item(world, "restricted");
        let facts = WorldLayoutFacts::new(world, world.alloc);
        assert_eq!(
            facts.const_unstable_denied(item(world, "denied"), restricted),
            Some(Name::of("unstable_f"))
        );
        assert_eq!(facts.const_unstable_denied(item(world, "permitted"), restricted), None);
        must_ok(check(world, "permitted"), "allowed unstable call");
        let Err(BootstrapError::Typeck(message)) = check(world, "denied") else {
            panic!("expected a const stability diagnostic")
        };
        assert!(message.as_str().contains("UnstableConstFn"), "{message}");
    });
}

#[test]
fn pure_non_const_call_checks_stability_before_evaluation() {
    with_world(r#"#![no_core]
        #[rustc_const_unstable(feature = "unstable_f", issue = "1")]
        fn restricted() / {} {}
        const fn denied() { restricted() }
        #[rustc_allow_const_fn_unstable(unstable_f)]
        const fn permitted() { restricted() }
    "#, true, |world| {
        let restricted = item(world, "restricted");
        assert!(matches!(world.const_kind(restricted), FnKind::NotConst));
        assert_eq!(
            signature(world, "restricted").call_purity(Some(BLAZE)),
            Some(ConstPurityVerdict::AllowedByPurity)
        );
        let facts = WorldLayoutFacts::new(world, world.alloc);
        assert_eq!(
            facts.const_unstable_denied(item(world, "denied"), restricted),
            Some(Name::of("unstable_f"))
        );
        let Err(BootstrapError::Typeck(message)) = check(world, "denied") else {
            panic!("expected the stability gate during body checking")
        };
        assert!(message.as_str().contains("first UnstableConstFn at"), "{message}");
        must_ok(check(world, "permitted"), "allowed unstable pure call");
    });
}

#[test]
fn named_calls_bind_labels_and_honor_positional_opt_outs() {
    with_world("#![no_core]
        fn slice(offset: u8, len: u8) {}
        fn skip(_offset: u8, len: u8) {}
        fn named() { slice(len: 2, offset: 1) }
        fn opted_out() { skip(1, 2) }
        fn ambiguous() { slice(1, 2) }
    ", true, |world| {
        for name in ["named", "opted_out"] {
            must_ok(check(world, name), name);
        }
        let result = check(world, "ambiguous");
        let Err(BootstrapError::Typeck(message)) = result else { panic!("expected positional diagnostic") };
        assert!(message.as_str().contains("AdjacentSameTypePositionalArgs"), "{message}");
    });
}

#[test]
fn indirect_calls_keep_the_parameter_row_through_local_bindings() {
    with_world("#![no_core]
        fn direct(cb: fn() / {}) { cb(); }
        fn forwarded(cb: fn() / {}) { let f = cb; f(); }
        fn mixed(other: fn() / {block}, cb: fn() / {}) { cb(); }
        fn permitted(cb: fn() / {block}) / {block} { let f = cb; f(); }
        fn denied(cb: fn() / {block}) { let f = cb; f(); }
        fn mixed_denied(other: fn() / {block}, cb: fn() / {}) { other(); }
        fn wait() / {block} {}
        fn unrelated(cb: fn() / {}) { cb(); wait(); }
    ", true, |world| {
        for name in ["direct", "forwarded", "mixed", "permitted"] {
            must_ok(check(world, name), name);
        }
        for name in ["denied", "mixed_denied", "unrelated"] {
            let Err(BootstrapError::Typeck(message)) = check(world, name) else {
                panic!("expected a call to exceed the implicit pure row in {name}")
            };
            assert!(message.as_str().contains("first EffectRowViolation at"), "{message}");
        }
    });
}

#[test]
fn closure_coercion_checks_latent_effects_even_when_the_caller_allows_them() {
    with_world("#![no_core]
        fn take(f: fn(bool) -> bool / {}) {}
        fn compare(f: fn(u8, u8) -> bool / {}) {}
        fn blocking(f: fn(bool) -> bool / {block}) {}
        fn wait(x: bool) -> bool / {block} { x }
        fn accepted() { take(|x| !x); compare(|a, b| a < b); blocking(|x| wait(x)); }
        fn denied() / {block} { take(|x| wait(x)); }
    ", true, |world| {
        must_ok(check(world, "accepted"), "primitive operators and a permitted blocking closure");
        let Err(BootstrapError::Typeck(message)) = check(world, "denied") else {
            panic!("expected a blocking closure to exceed the pure pointer bound")
        };
        assert!(message.as_str().contains("first Mismatch at"), "{message}");
    });
}

#[test]
fn body_annotations_cannot_erase_callback_bounds() {
    for blaze in [false, true] {
        with_world("#![no_core]
            type Quiet = fn() / {};
            fn noisy() / {panic} {}
            fn consume<T>(value: T) {}
            fn probe() { let bad: Quiet = noisy; }
            fn cast() { let bad = noisy as Quiet; }
            fn explicit() { consume::<Quiet>(noisy); }
        ", blaze, |world| {
            for name in ["probe", "cast", "explicit"] {
                let Err(BootstrapError::Front(message)) = check(world, name) else {
                    panic!("expected a bounded body annotation refusal in {name}")
                };
                assert!(message.as_str().contains("function pointer effect bounds in body annotations"), "{message}");
            }
        });
    }
}

#[test]
fn unmarked_rust_pointers_accept_ordinary_functions_and_closures() {
    with_world("#![no_core]
        fn take(f: fn()) { f(); }
        fn ordinary() {}
        fn probe() { take(ordinary); take(|| ordinary()); }
    ", false, |world| {
        must_ok(check(world, "take"), "unmarked Rust pointer call");
        must_ok(check(world, "probe"), "ordinary Rust callbacks");
    });
}

#[test]
fn callback_effect_bounds_are_checked_at_the_call() {
    with_world("#![no_core]
        fn apply(f: fn() / {}) {}
        fn choose(first: fn() / {}, second: fn() / {panic}) {}
        fn quiet() {}
        fn noisy() / {panic} {}
        fn accepted() { apply(quiet); choose(second: noisy, first: quiet) }
        fn forwarded_ok(f: fn() / {}) { apply(f) }
        fn rejected() { apply(noisy) }
        fn reordered() { choose(second: quiet, first: noisy) }
        fn forwarded(f: fn() / {panic}) { apply(f) }
    ", true, |world| {
        must_ok(check(world, "accepted"), "pure callback");
        must_ok(check(world, "forwarded_ok"), "forwarded pure callback");
        for name in ["rejected", "reordered", "forwarded"] {
            let Err(BootstrapError::Typeck(message)) = check(world, name) else {
                panic!("expected a callback diagnostic in {name}")
            };
            assert!(message.as_str().contains("first Mismatch at"), "{message}");
        }
    });
}

fn assert_refusal(source: &'static str, blaze: bool, expected: &str) {
    lower(source, blaze, None, |result| {
        let Err(BootstrapError::Front(message)) = result else {
            panic!("expected front-end refusal for {source}")
        };
        // The surrounding item key and item-relative range vary with the fixture.
        let reason = message.as_str().split_once("Form { what: \"")
            .and_then(|(_, rest)| rest.split_once("\", range: "))
            .map(|(what, _)| what);
        assert_eq!(reason, Some(expected), "{source}: {message}");
    });
}

#[test]
fn malformed_signatures_never_publish_authority() {
    let pure = "pure fn requires the empty effect row";
    let capability = "capabilities belong in using, not in the effect row";
    for (source, blaze, expected) in [
        ("#![no_core]\npure fn bad() / {panic} {}", false, pure),
        ("#![no_core]\n#[blaze::pure(extra)] fn bad() {}", false, "invalid arguments to effect bound"),
        ("#![no_core]\n#[blaze::expect(panic)] fn bad() / {panic} {}", false, "exact effect row combined with bound"),
        ("#![no_core]\n#[blaze::expect(panic, panic, bogus)] fn bad() {}", false, "unknown effect word"),
        ("#![no_core]\n#[blaze::pure(extra)] pure fn bad() / {panic} {}", false, "invalid arguments to effect bound"),
        ("#![no_core]\nfn bad() / {panic, panic} {}", false, "repeated effect word"),
        ("#![no_core]\nfn bad() / {device, block} {}", false, "device declaration includes host-only effects"),
        ("#![no_core]\nfn bad(f: pure fn() / {panic}) {}", false, pure),
        ("#![no_core]\nfn bad(f: fn() / {net}) {}", true, capability),
        ("#![no_core]\nfn bad() / {alloc} {}", true, capability),
    ] {
        assert_refusal(source, blaze, expected);
    }
    // The colon makes this different from the ZIR-synthesized `using (alloc)`.
    for blaze in [false, true] {
        assert_refusal("#![no_core]\nfn bad() using (alloc:) {}", blaze, "a parameter with no type");
    }
}

#[test]
fn named_calls_evaluate_in_source_order_and_pass_in_parameter_order() {
    use blaze_build::Subst;
    use blaze_hash::{FixedState, Map, MapOpts};
    use blaze_lir::View;
    use blaze_lir::func::RefId;
    use blaze_lir::interp::{CalleeProvider, EvalMem, EvalOutcome, eval};
    use blaze_own::{DropWith, LinearGuard};
    use blaze_typeck::List;

    struct Slice<'a>(View<'a>);

    impl CalleeProvider for Slice<'_> {
        fn lookup_callee_from(&self, caller: View<'_>, id: RefId) -> Option<View<'_>> {
            (caller.try_reference(id)?.place == 0).then_some(self.0)
        }
    }

    // Evaluating offset first returns 0. Passing the values in source order returns 2.
    with_world("#![no_core]
        fn slice(offset: u32, len: u32) -> u32 { offset }
        fn named() -> u32 {
            let mut next: u32 = 0;
            slice(len: { next = 1; 2 }, offset: next)
        }
        const RESULT: u32 = named();
    ", true, |world| {
        let alloc = world.alloc;
        let mut ground = PortableTys::new_in(alloc);
        let mut layouts = Layouts::new_in(alloc);
        let mut codes = Codes::new_in(alloc);
        let result = item(world, "RESULT");
        must_ok(
            world.eval_const_settled(result, List::EMPTY, &mut ground, &mut layouts, &mut codes),
            "evaluate named call",
        );
        assert_eq!(world.const_store.scalar_bits.get(&result).copied(), Some(1));

        let pre_eval = Map::new(MapOpts { hasher: FixedState, alloc, capacity: None });
        let mut compile = |name: &str| {
            let key = item(world, name);
            let entry = must_some(world.checked_bodies.get(&key), name);
            let sig = must_some(world.fn_sig_view(key), name);
            let zir = entry.zir.view();
            let adts = super::BodyBuildAdts::new(world, key, Some(&zir), &pre_eval, world.bump);
            let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
            must_ok(super::arguments::build(entry, &sig, &mut subst, &adts, alloc), name)
        };
        let named = compile("named");
        let slice = compile("slice");
        assert_eq!(named.refs.len(), 1);
        assert_eq!(named.refs.first().map(|callee| callee.item), Some(item(world, "slice")));
        let mut mem = LinearGuard::new(EvalMem::new(), |mem| mem.drop_with(alloc));
        let report = eval(named.func.view(), &[], &mut mem, &Slice(slice.func.view()), alloc);
        assert_eq!(report.outcome, EvalOutcome::Returned([1, 0], 1));
    });
}

#[test]
fn callback_bounds_cover_const_and_static_initializers_and_reads() {
    for blaze in [false, true] {
        with_world("#![no_core]
            type Quiet = fn() / {};
            fn quiet() / {} {}
            fn noisy() / {panic} {}
            const BAD: Quiet = noisy;
            static BAD_STATIC: Quiet = noisy;
            const OK: Quiet = quiet;
            static OK_STATIC: Quiet = quiet;
            const FORWARDED: Quiet = OK;
            static LOUD: fn() / {panic} = noisy;
            fn invoke() / {} { OK(); OK_STATIC(); }
            fn denied() -> Quiet { LOUD }
        ", blaze, |world| {
            assert!(world.has_bounded_fn_ptrs);
            for name in ["OK", "OK_STATIC", "FORWARDED", "LOUD", "invoke"] {
                must_ok(check(world, name), name);
            }
            for name in ["BAD", "BAD_STATIC", "denied"] {
                let Err(BootstrapError::Typeck(message)) = check(world, name) else {
                    panic!("expected callback bound violation in {name}")
                };
                assert!(message.as_str().contains("first Mismatch at"), "{message}");
            }
        });
    }
}

#[test]
fn mutable_static_callback_bounds_require_write_checks() {
    lower("#![no_core]
        type Quiet = fn() / {};
        fn quiet() / {} {}
        static mut SLOT: Quiet = quiet;
    ", false, None, |result| {
        let Err(BootstrapError::Front(message)) = result else {
            panic!("expected refusal of a mutable bounded callback")
        };
        assert!(message.as_str().contains("cannot enforce callback bounds on writes"), "{message}");
    });
}

#[test]
fn alias_substitution_preserves_only_root_callback_bounds() {
    for source in [
        "#![no_core]\ntype Caller<T> = fn(T); fn invoke(k: Caller<fn() / {}>) {}",
        "#![no_core]\ntype Caller<T = fn() / {}> = fn(T); fn invoke(k: Caller) {}",
        "#![no_core]\ntype Caller<T> = fn(T); type Via<T> = Caller<T>; type Bad = Via<fn() / {}>;",
        "#![no_core]\ntype Pick<T, U = T, V = fn(U)> = V; fn invoke(k: Pick<fn() / {}>) {}",
        "#![no_core]\ntype Pick<T = fn() / {}, U = (T,)> = U; fn invoke(k: Pick) {}",
    ] {
        assert_refusal(source, false, "nested function pointer effect bounds are unsupported");
    }
    with_world("#![no_core]
        type Id<T> = T;
        type Pick<T, U = T> = U;
        fn accept(a: Id<fn() / {}>, b: Pick<Id<fn() / {panic}>>) {}
    ", false, |world| {
        assert_eq!(signature(world, "accept").fn_ptr_effects.as_slice(), &[
            (0, EffectSet::PURE), (1, EffectSet::PANIC),
        ]);
    });
}

#[test]
fn composite_callback_bounds_are_refused_before_erasure() {
    for source in [
        "#![no_core]\ntype Quiet = fn() / {}; fn noisy() / {panic} {} const BAD: [Quiet; 1] = [noisy];",
        "#![no_core]\ntype Quiet = fn() / {}; fn probe(x: (Quiet,)) {}",
        "#![no_core]\ntype Quiet = fn() / {}; fn probe(x: &[Quiet]) {}",
        "#![no_core]\ntype Quiet = fn() / {}; fn probe(x: &Quiet) {}",
        "#![no_core]\ntype Quiet = fn() / {}; fn probe(x: &mut Quiet) {}",
        "#![no_core]\ntype Quiet = fn() / {}; fn probe(x: *const Quiet) {}",
        "#![no_core]\ntype Quiet = fn() / {}; fn probe(x: *mut Quiet) {}",
        "#![no_core]\ntype Quiet = fn() / {}; struct Wrap<T>(T); fn probe(x: Wrap<Quiet>) {}",
        "#![no_core]\ntype Quiet = fn() / {}; trait Use<T> {} fn probe<T: Use<Quiet>>() {}",
        "#![no_core]\ntype Quiet = fn() / {}; struct Wrap { callback: Quiet }",
    ] {
        assert_refusal(source, false, "nested function pointer effect bounds are unsupported");
    }
}
