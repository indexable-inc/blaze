//! `unit_crates`: which units become crates, their dependencies by index, and the refusal of a
//! dependency on a unit not kept.

use std::vec::Vec;

use blaze_manifest::lock::{Lock, LockId};
use blaze_own::Alloc;
use blaze_toolchain::record::{CrateIn, TargetIn, UnitIn};
use blaze_toolchain::{Role, ToolchainView, UnitKind as ToolchainKind};
use blaze_unit_graph::{CfgAtom, ExtraUnit, Resolver, Scratch, Text, Unit, UnitDep, UnitGraph, UnitId, UnitKind, scratch};
use edition::PackageEdition;

use super::{Member, Origin, RefusedCrate, UnitsError, unit_crates, unit_key};

/// The workspace member of lock package `id`, at `m<id>` under the workspace.
fn member(id: u32) -> Member<'static> {
    let dir: &'static str = std::boxed::Box::leak(std::format!("m{id}").into_boxed_str());
    Member::new(LockId(id), dir).expect("a plain dir")
}

const TRIPLE: &str = "aarch64-apple-darwin";
const WINDOWS: &str = "aarch64-pc-windows-msvc";

fn a() -> Alloc<'static> {
    Alloc::global()
}

fn t(s: &str) -> Text<'static> {
    Text::from_str_in(s, a())
}

/// Rust std and bstd's pinned lang providers, with the windows-link shim on Windows.
fn toolchain() -> Vec<u8> {
    toolchain_with_machine_deps(&[("blaze_own", 7), ("core", 0)])
}

fn toolchain_with_machine_deps(machine_deps: &'static [(&'static str, u32)]) -> Vec<u8> {
    let krate = |name: &'static str, role: Role, digest: u8| CrateIn {
        name,
        version: "0.0.0",
        edition: "2024",
        lib: name,
        root: "src/lib.rs",
        dir: name,
        role,
        pack_kind: 3,
        pack_len: 1,
        pack: [digest; 32],
    };
    let crates = [
        krate("core", Role::Core, 1),
        krate("alloc", Role::Alloc, 2),
        krate("std", Role::Std, 3),
        krate("proc_macro", Role::ProcMacro, 4),
        CrateIn { name: "blaze-std", version: "1.0.0", ..krate("bstd", Role::Bstd, 5) },
        CrateIn { name: "blaze-own", version: "1.0.0", ..krate("blaze_own", Role::Blaze, 6) },
        CrateIn { name: "blaze-machine", version: "1.0.0", ..krate("blaze_machine", Role::Blaze, 7) },
        CrateIn { name: "windows-link", ..krate("windows_link", Role::Library, 8) },
    ];
    let lib = |krate: u32, deps: &'static [(&'static str, u32)]| UnitIn { krate, kind: ToolchainKind::Lib, for_host: false, root: "src/lib.rs", features: &[], deps, sysroot: blaze_toolchain::ImplicitSysroot::Core };
    let units = [
        lib(0, &[]),
        lib(1, &[("core", 0)]),
        lib(2, &[("alloc", 1), ("core", 0)]),
        lib(3, &[("core", 0), ("std", 2)]),
        lib(4, &[("blaze_machine", 6), ("blaze_own", 7), ("core", 0)]),
        // The unrelated blaze-own row precedes the one pinned by bstd.
        lib(5, &[("core", 0)]),
        lib(6, machine_deps),
        UnitIn { features: &["std"], ..lib(5, &[("core", 0)]) },
    ];
    let cfg = [("target_os", Some("macos")), ("unix", None)];
    let win_std = UnitIn {
        features: &["backtrace", "windows_raw_dylib"],
        ..lib(2, &[("alloc", 1), ("core", 0), ("windows_link", 8)])
    };
    let win_units = [units[0], units[1], win_std, units[3], units[4], units[5], units[6], units[7], lib(7, &[])];
    let targets = [
        TargetIn { triple: TRIPLE, units: &units, cfg: &cfg },
        TargetIn { triple: WINDOWS, units: &win_units, cfg: &[("target_os", Some("windows")), ("windows", None)] },
    ];
    let Ok(bytes) = blaze_toolchain::record::write(&crates, &targets, a()) else { panic!("invalid toolchain fixture") };
    crate::guarded::guard(bytes, a()).0.as_slice().to_vec()
}

#[test]
fn arm64_windows_sysroot_selects_raw_dylib_once_in_cfg_and_unit_key() {
    let bytes = toolchain();
    let view = ToolchainView::open(&bytes, ToolchainView::id_of_bytes(&bytes)).expect("fixture");
    let mut crates = crate::GuardedVec::new_in(a());
    let _ = with alloc = a() {
        let sys = blaze_toolchain::sysroot(&view, WINDOWS, false).expect("Windows sysroot");
        let all = crate::GuardedVec::from_iter_in(view.units(WINDOWS).expect("Windows units"), a());
        super::toolchain_crates(view, WINDOWS, sys, &all, &mut [], true, false, false, &mut crates).expect("Windows sysroot")
    };
    const RAW: &str = "windows_raw_dylib";
    for c in crates.iter() {
        let expected: &[&str] = match c.name {
            "std" => &["backtrace", RAW],
            "windows_link" => &[RAW],
            _ => &[],
        };
        assert_eq!(c.features.as_slice(), expected);
        assert_eq!(c.cfg.iter().filter(|atom| **atom == ("feature", Some(RAW))).count(), usize::from(!expected.is_empty()));
    }
    let shim = crates.iter().find(|c| c.name == "windows_link").expect("shim");
    let expected_key = super::toolchain_unit_hasher(&[8; 32], ToolchainKind::Lib, "2024", [RAW].into_iter()).finish();
    assert_eq!(shim.key.0, expected_key);
    let row = view.units(WINDOWS).expect("Windows units").nth(8).expect("shim row");
    let mut krate = view.krate(row.krate);
    for other in [TRIPLE, "x86_64-pc-windows-msvc", "wasm32-wasip1"] {
        assert!(super::toolchain_features(other, &krate, &row).next().is_none());
    }
    krate.role = Role::Registry;
    assert!(super::toolchain_features(WINDOWS, &krate, &row).next().is_none());
}

const LOCK: &str = r#"version = 4

[[package]]
name = "app"
version = "0.1.0"
dependencies = [
 "dep",
 "pm",
 "syn",
]

[[package]]
name = "dep"
version = "1.0.0"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "0000000000000000000000000000000000000000000000000000000000000000"

[[package]]
name = "pm"
version = "1.0.0"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "0000000000000000000000000000000000000000000000000000000000000000"
dependencies = [
 "syn",
]

[[package]]
name = "syn"
version = "2.0.0"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "0000000000000000000000000000000000000000000000000000000000000000"
"#;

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
        version: t("1.0.0"),
        kind,
        for_host,
        feature_side: if for_host { blaze_unit_graph::HostFeatureSide::Host } else { blaze_unit_graph::HostFeatureSide::Target },
        edition: PackageEdition::of_manifest("2021").expect("an edition"),
        crate_name: t(name),
        root: t("src/lib.rs"),
        features: scratch(a()),
        cfg,
        deps: d,
        build_script: None,
        links: None,
    }
}

fn graph(units: Vec<Unit<'static>>) -> UnitGraph<'static> {
    let units = with alloc = a() { Scratch::from_iter(units) };
    UnitGraph { units, resolver: Resolver::V3, meta: scratch(a()), left_out: scratch(a()) }
}

const LOCK_OWN: &str = r#"version = 4
[[package]]
name = "app"
version = "1.0.0"
dependencies = ["blaze-own"]
[[package]]
name = "blaze-own"
version = "1.0.0"
dependencies = ["leaf"]
[[package]]
name = "leaf"
version = "1.0.0"
"#;

#[test]
fn bstd_pins_the_later_provider_and_rejects_a_second_transitive_match() {
    let Ok(lock) = Lock::read(LOCK_OWN.as_bytes(), a()) else { panic!("invalid lock") };
    let mut app = unit(0, "app", UnitKind::Lib, false, &[("own", 1)]);
    let Ok(edition) = PackageEdition::of_manifest("blaze-2026.11") else { panic!("missing Blaze edition") };
    app.edition = edition;
    let mut own = unit(1, "blaze-own", UnitKind::Lib, false, &[]);
    own.crate_name = t("blaze_own");
    let g = graph(std::vec![app, own]);
    let bytes = toolchain();
    let Ok(view) = ToolchainView::open(&bytes, ToolchainView::id_of_bytes(&bytes)) else { panic!("invalid shelf") };
    let Ok(list) = unit_crates(&g, &lock, &[member(0)], view, TRIPLE, a()) else { panic!("shared provider") };
    let mut own = list.crates.iter().enumerate().filter(|(_, c)| c.name == "blaze_own");
    let Some((index, pinned)) = own.next() else { panic!("missing pinned provider") };
    assert_eq!(pinned.origin, Origin::Toolchain { unit: 7, krate: 5 });
    assert!(list.crates.iter().any(|c| c.name == "app" && c.deps.contains(&("own", index))));
    assert!(own.next().is_none());

    let bytes = toolchain_with_machine_deps(&[("blaze_own", 5), ("core", 0)]);
    let Ok(view) = ToolchainView::open(&bytes, ToolchainView::id_of_bytes(&bytes)) else { panic!("invalid shelf") };
    assert_eq!(
        unit_crates(&g, &lock, &[member(0)], view, TRIPLE, a()).err(),
        Some(UnitsError::AmbiguousProvider { package: "blaze-own", first: 5, second: 7 })
    );
}

#[test]
fn external_blaze_dependencies_share_pinned_lang_items_but_members_keep_their_sources() {
    use crate::resolve::{SourceTexts, resolve_crates};

    const EXTERNAL: &str = r#"version = 4
[[package]]
name = "app"
version = "1.0.0"
dependencies = ["blaze-api"]
[[package]]
name = "blaze-api"
version = "1.0.0"
dependencies = ["blaze-own", "blaze-machine", "blaze-std"]
[[package]]
name = "blaze-own"
version = "1.0.0"
[[package]]
name = "blaze-machine"
version = "1.0.0"
[[package]]
name = "blaze-std"
version = "1.0.0"
"#;
    let bytes = toolchain();
    let Ok(view) = ToolchainView::open(&bytes, ToolchainView::id_of_bytes(&bytes)) else { panic!("invalid shelf") };
    let Ok(lock) = Lock::read(EXTERNAL.as_bytes(), a()) else { panic!("invalid lock") };
    let Ok(edition) = PackageEdition::of_manifest("blaze-2026.11") else { panic!("missing Blaze edition") };
    let mut app = unit(0, "app", UnitKind::Lib, false, &[("blaze_api", 1)]);
    app.edition = edition;
    let mut api = unit(1, "blaze-api", UnitKind::Lib, false, &[("machine", 3), ("own", 2), ("runtime", 4)]);
    api.crate_name = t("blaze_api");
    let provider = |id, package: &str, lib: &str| {
        let mut u = unit(id, package, UnitKind::Lib, false, &[]);
        u.crate_name = t(lib);
        u
    };
    let g = graph(std::vec![
        app, api, provider(2, "blaze-own", "blaze_own"), provider(3, "blaze-machine", "blaze_machine"), provider(4, "blaze-std", "bstd"),
    ]);
    let Ok(list) = unit_crates(&g, &lock, &[member(0)], view, TRIPLE, a()) else { panic!("external crate list") };
    let Some(api) = list.crates.iter().find(|c| c.name == "blaze_api") else { panic!("missing public dependency") };
    for (alias, lib) in [("own", "blaze_own"), ("machine", "blaze_machine"), ("runtime", "bstd")] {
        let mut matches = list.crates.iter().enumerate().filter(|(_, c)| c.name == lib);
        let Some((index, pinned)) = matches.next() else { panic!("missing {lib}") };
        assert!(matches!(pinned.origin, Origin::Toolchain { .. }));
        assert!(matches.next().is_none(), "duplicate {lib}");
        assert!(api.deps.contains(&(alias, index)));
    }

    struct Sources;
    impl<'a> SourceTexts<'a> for Sources {
        fn read(&self, _: usize, path: &str) -> Option<&'a str> {
            Some(if path.ends_with("/blaze_own/src/lib.rs") || path == "/package/2/src/lib.rs" {
                "#![no_core]\n#[blaze::drop_with] pub trait DropWith<C> {}"
            } else {
                "#![no_core]\n"
            })
        }
    }
    let inputs = list.inputs();
    let names = match resolve_crates(&inputs, list.sysroot, &Sources, &crate::task::Serial, blaze_own::testing::bump()) {
        Ok(names) => names,
        Err(error) => panic!("resolve external crates: {error}"),
    };
    let drops = (0..inputs.len()).flat_map(|i| names.krate(i).tables.langs.iter()).filter(|l| l.name == "blaze_drop_with");
    assert_eq!(drops.count(), 1);

    let Ok(local) = unit_crates(&g, &lock, &[member(0), member(2)], view, TRIPLE, a()) else { panic!("self-build crate list") };
    let Some(index) = local.crates.iter().position(|c| c.origin == Origin::Unit(UnitId(2))) else { panic!("missing local blaze-own") };
    assert!(local.crates.iter().any(|c| c.name == "blaze_api" && c.deps.contains(&("own", index))));
    assert!(local.crates.iter().any(|c| c.name == "blaze_own" && matches!(c.origin, Origin::Toolchain { .. })));
}

#[test]
fn pinned_provider_checks_features_before_following_workspace_dependencies() {
    let bytes = toolchain();
    let Ok(view) = ToolchainView::open(&bytes, ToolchainView::id_of_bytes(&bytes)) else { panic!("invalid shelf") };
    let Ok(lock) = Lock::read(LOCK_OWN.as_bytes(), a()) else { panic!("invalid lock") };
    let Ok(edition) = PackageEdition::of_manifest("blaze-2026.11") else { panic!("missing Blaze edition") };
    let mut app = unit(0, "app", UnitKind::Lib, false, &[("renamed", 1)]);
    app.edition = edition;
    let mut own = unit(1, "blaze-own", UnitKind::Lib, false, &[("leaf", 2)]);
    own.crate_name = t("blaze_own");
    own.features.push(t("std"));
    own.build_script = Some(UnitId(3));
    let mut leaf = unit(2, "leaf", UnitKind::Lib, false, &[]);
    leaf.build_script = Some(UnitId(4));
    let mut g = graph(std::vec![
        app, own, leaf,
        unit(1, "blaze-own", UnitKind::BuildScript, true, &[]),
        unit(2, "leaf", UnitKind::BuildScript, true, &[]),
    ]);
    {
        let Ok(list) = unit_crates(&g, &lock, &[member(0)], view, TRIPLE, a()) else { panic!("compatible provider") };
        assert_eq!(list.crates.len(), list.toolchain + 1);
        assert_eq!(list.build_scripts, 0);
        assert_eq!(list.sysroot.std, None, "the discarded Rust units must not pull in std");
        let Some(app) = list.crates.last() else { panic!("missing app") };
        let [("renamed", index)] = app.deps.as_slice() else { panic!("missing provider edge") };
        let Some(pinned) = list.crates.get(*index) else { panic!("bad provider index") };
        assert_eq!(pinned.name, "blaze_own");
        assert!(matches!(pinned.origin, Origin::Toolchain { .. }));
        assert!(pinned.features.contains(&"std"));
    }
    {
        let Ok(local) = unit_crates(&g, &lock, &[member(0), member(1)], view, TRIPLE, a()) else { panic!("member provider") };
        assert!(local.crates.iter().any(|c| c.name == "leaf"));
        assert_eq!(local.build_scripts, 2);
    }
    let Some(own) = g.units.as_mut_slice().get_mut(1) else { panic!("missing workspace provider") };
    own.features.push(t("testing"));
    assert_eq!(
        unit_crates(&g, &lock, &[member(0)], view, TRIPLE, a()).err(),
        Some(UnitsError::ProviderFeature { package: "blaze-own", feature: "testing" })
    );
    let Some(own) = g.units.as_mut_slice().get_mut(1) else { panic!("missing workspace provider") };
    own.features.clear();
    own.version = t("2.0.0");
    assert_eq!(
        unit_crates(&g, &lock, &[member(0)], view, TRIPLE, a()).err(),
        Some(UnitsError::ProviderVersion { package: "blaze-own", requested: "2.0.0", pinned: "1.0.0" })
    );
}

#[test]
fn binary_and_integration_tests_with_the_same_name_have_distinct_keys() {
    let binary = unit(0, "app", UnitKind::Test { bin: Some(t("demo")) }, false, &[]);
    let extra = ExtraUnit { name: t("demo"), harness: true, test: true, required_features: scratch(a()) };
    let integration = unit(0, "app", UnitKind::IntegrationTest(extra), false, &[]);
    // Keep even the root identical so only the kind distinguishes the two tests.
    with alloc = a() {
        assert_ne!(unit_key(&binary, ""), unit_key(&integration, ""));
    }
}

#[test]
fn workspace_unit_keys_cover_syntax_and_blaze_editions() {
    let key = |edition: &str| {
        let mut u = unit(0, "app", UnitKind::Lib, false, &[]);
        u.edition = PackageEdition::of_manifest(edition).expect("an edition");
        with alloc = a() { unit_key(&u, "") }
    };
    let rust_2021 = key("2021");
    let rust_2024 = key("2024");
    let blaze = key("blaze-2026.11");
    assert_ne!(rust_2021, rust_2024);
    assert_ne!(rust_2021, blaze);
    assert_ne!(rust_2024, blaze);
}

#[test]
fn workspace_unit_keys_cover_the_package_relative_root_crate_name_and_harness() {
    let mut u = unit(0, "app", UnitKind::Lib, false, &[]);
    with alloc = a() {
        let original = unit_key(&u, "");
        u.root = t("src/other.rs");
        assert_ne!(original, unit_key(&u, ""));
        u.root = t("src/lib.rs");
        u.crate_name = t("app_renamed");
        assert_ne!(original, unit_key(&u, ""));

        let with_harness = unit(
            0,
            "app",
            UnitKind::IntegrationTest(ExtraUnit { name: t("demo"), harness: true, test: true, required_features: scratch(a()) }),
            false,
            &[],
        );
        let without_harness = unit(
            0,
            "app",
            UnitKind::IntegrationTest(ExtraUnit { name: t("demo"), harness: false, test: true, required_features: scratch(a()) }),
            false,
            &[],
        );
        assert_ne!(unit_key(&with_harness, ""), unit_key(&without_harness, ""));
    }
}

#[test]
fn a_proc_macro_is_kept_without_its_host_deps_and_a_dropped_dep_is_refused() {
    let bytes = toolchain();
    let view = ToolchainView::open(&bytes, ToolchainView::id_of_bytes(&bytes)).expect("its own id");
    let lock = Lock::read(LOCK.as_bytes(), a()).expect("the lock");
    let members = [member(0)];

    // app (lib, with a build script) on dep and on the proc macro pm, whose host dep syn is
    // not followed.
    let mut app = unit(0, "app", UnitKind::Lib, false, &[("dep", 1), ("pm", 2)]);
    app.build_script = Some(UnitId(4));
    let g = graph(std::vec![
        app,
        unit(1, "dep", UnitKind::Lib, false, &[]),
        unit(2, "pm", UnitKind::ProcMacro, true, &[("syn", 3)]),
        unit(3, "syn", UnitKind::Lib, true, &[]),
        unit(0, "app", UnitKind::BuildScript, true, &[]),
    ]);
    let crates = unit_crates(&g, &lock, &members, view, TRIPLE, a()).expect("the crates");
    let names: Vec<&str> = crates.crates.iter().map(|c| c.name).collect();
    assert_eq!(names, ["core", "alloc", "std", "proc_macro", "app", "dep", "pm"]);
    assert_eq!(crates.toolchain, 4);
    assert_eq!(crates.build_scripts, 1);
    let app = &crates.crates[4];
    assert_eq!(app.origin, Origin::Unit(UnitId(0)));
    assert_eq!(app.deps.as_slice(), [("dep", 5), ("pm", 6)]);
    assert_eq!(app.root.as_str(), "/package/0/src/lib.rs");
    assert!(crates.crates[6].deps.is_empty(), "a proc macro's host deps are not followed");
    assert!(crates.crates[6].implicit.proc_macro);
    assert_eq!(crates.crates[2].deps.as_slice(), [("alloc", 1), ("core", 0)]);
    assert_eq!(crates.sysroot.std.map(|it| it.0), Some(2));
    assert_eq!(crates.sysroot.proc_macro.map(|it| it.0), Some(3));
    assert_eq!(crates.sysroot.bstd, None);
    let keys: std::collections::BTreeSet<_> = crates.crates.iter().map(|c| c.key).collect();
    assert_eq!(keys.len(), 7, "every crate's key is its own");

    // app on syn directly: syn is a host unit, not kept.
    let g = graph(std::vec![unit(0, "app", UnitKind::Lib, false, &[("syn", 1)]), unit(3, "syn", UnitKind::Lib, true, &[])]);
    let refused = unit_crates(&g, &lock, &members, view, TRIPLE, a()).err();
    assert_eq!(
        refused,
        Some(UnitsError::DependencyNotKept { krate: "app", kind: "lib", dep: "syn", dep_kind: "lib", dep_for_host: true })
    );
}

/// A member's test units (the graph makes them when tests are asked) are crates of the list:
/// roots, with `test` in their cfg, their dev-dependencies followed, each under its own key.
/// Before: only `Lib` and `Bin` units were roots and kept, so `--tests` solved no unit with
/// `test` on (the names here were `core, alloc, std, app`).
///
/// Expected line: `test units::tests::a_members_test_units_are_crates_with_test_in_their_cfg ... ok`.
#[test]
fn a_members_test_units_are_crates_with_test_in_their_cfg() {
    let bytes = toolchain();
    let view = ToolchainView::open(&bytes, ToolchainView::id_of_bytes(&bytes)).expect("its own id");
    let lock = Lock::read(LOCK.as_bytes(), a()).expect("the lock");
    let members = [member(0)];
    let test_of = |bin: Option<&str>, deps: &[(&str, u32)]| {
        let mut u = unit(0, "app", UnitKind::Test { bin: bin.map(t) }, false, deps);
        u.cfg.push(CfgAtom::flag("test", a()));
        u
    };
    // app's library, its test unit on the dev-dependency dep, and the test units of two binaries.
    let g = graph(std::vec![
        unit(0, "app", UnitKind::Lib, false, &[]),
        unit(1, "dep", UnitKind::Lib, false, &[]),
        test_of(None, &[("dep", 1)]),
        test_of(Some("one"), &[("app", 0)]),
        test_of(Some("two"), &[("app", 0)]),
    ]);
    let crates = unit_crates(&g, &lock, &members, view, TRIPLE, a()).expect("the crates");
    let names: Vec<&str> = crates.crates.iter().map(|c| c.name).collect();
    assert_eq!(names, ["core", "alloc", "std", "proc_macro", "app", "dep", "app", "app", "app"]);
    let has_test = |at: usize| crates.crates[at].cfg.iter().any(|(name, value)| *name == "test" && value.is_none());
    assert!(!has_test(4), "the library's own unit is compiled without `test`");
    assert!(has_test(6) && has_test(7) && has_test(8), "each test unit is compiled with `test`");
    assert_eq!(crates.crates[6].origin, Origin::Unit(UnitId(2)));
    assert_eq!(crates.crates[6].deps.as_slice(), [("dep", 5)], "the dev-dependency is followed from the test unit");
    assert_eq!(crates.crates[7].deps.as_slice(), [("app", 4)]);
    let keys: std::collections::BTreeSet<_> = crates.crates.iter().map(|c| c.key).collect();
    assert_eq!(keys.len(), 9, "every crate's key is its own: the library's, its test unit's and each binary's test unit's");
}

/// D89 (a): a MEMBER's proc macro (`pm`, package 2) is built for `wasm32-wasip1` (rule 10), so
/// its dependency `syn` is a crate of the macro side: the same unit under that target's cfg
/// and a key of its own (rule 21), with the side's `core`, `alloc`, `std` and `proc_macro`.
/// The proc macro's `deps` point at those copies. Before, its deps were empty, so tempo's
/// `tempo_precompiles_macros` named `syn::Expr` into nothing (census brief 5). Without a
/// `wasm32-wasip1` cut the list is still made: the normal member `app` is a crate as before,
/// and the proc macro alone is refused by name (rule 20), never given the host's crates.
///
/// Expected line: `test units::tests::a_member_proc_macro_resolves_its_dependencies_on_the_macro_side ... ok`.
#[test]
fn a_member_proc_macro_resolves_its_dependencies_on_the_macro_side() {
    const MACRO: &str = "wasm32-wasip1";
    let toolchain_with = |macro_side: bool| -> Vec<u8> {
        let krate = |name: &'static str, role: Role, digest: u8| CrateIn {
            name,
            version: "0.0.0",
            edition: "2024",
            lib: name,
            root: "src/lib.rs",
            dir: name,
            role,
            pack_kind: 3,
            pack_len: 1,
            pack: [digest; 32],
        };
        let crates = [
            krate("core", Role::Core, 1),
            CrateIn { edition: "blaze-2026.11", ..krate("alloc", Role::Alloc, 2) },
            krate("std", Role::Std, 3),
            krate("proc_macro", Role::ProcMacro, 4),
            krate("bstd", Role::Bstd, 5),
        ];
        let lib = |krate: u32, deps: &'static [(&'static str, u32)]| UnitIn { krate, kind: ToolchainKind::Lib, for_host: false, root: "src/lib.rs", features: &[], deps, sysroot: blaze_toolchain::ImplicitSysroot::Core };
        let units = [lib(0, &[]), lib(1, &[("core", 0)]), lib(2, &[("alloc", 1), ("core", 0)]), lib(3, &[("core", 0), ("std", 2)]), lib(4, &[("core", 0)])];
        let host_cfg = [("target_os", Some("macos")), ("unix", None)];
        let wasm_cfg = [
            ("target_arch", Some("wasm32")),
            ("target_endian", Some("little")),
            ("target_env", Some("p1")),
            ("target_family", Some("wasm")),
            ("target_os", Some("wasi")),
            ("target_pointer_width", Some("32")),
        ];
        let host = TargetIn { triple: TRIPLE, units: &units, cfg: &host_cfg };
        let wasm = TargetIn { triple: MACRO, units: &units, cfg: &wasm_cfg };
        let targets: &[TargetIn<'_>] = if macro_side { &[host, wasm] } else { &[host] };
        blaze_toolchain::record::write(&crates, targets, a()).expect("a record").to_vec()
    };
    let lock = Lock::read(LOCK.as_bytes(), a()).expect("the lock");
    // app and its proc macro pm are both members; pm's host-side syn is followed onto the
    // macro side, app's target-side syn stays the target's.
    let members = [member(0), member(2)];
    let g = || {
        graph(std::vec![
            unit(0, "app", UnitKind::Lib, false, &[("pm", 2), ("syn", 1)]),
            unit(3, "syn", UnitKind::Lib, false, &[]),
            unit(2, "pm", UnitKind::ProcMacro, true, &[("syn", 3)]),
            unit(3, "syn", UnitKind::Lib, true, &[]),
        ])
    };

    let bytes = toolchain_with(true);
    let view = ToolchainView::open(&bytes, ToolchainView::id_of_bytes(&bytes)).expect("its own id");
    let g1 = g();
    let crates = unit_crates(&g1, &lock, &members, view, TRIPLE, a()).expect("the crates");
    let names: Vec<&str> = crates.crates.iter().map(|c| c.name).collect();
    assert_eq!(names, ["core", "alloc", "std", "proc_macro", "app", "syn", "pm", "core", "alloc", "std", "proc_macro", "syn"]);
    // The same toolchain library on both sides uses Rust 2024 syntax and the Blaze prelude.
    for lib in [&crates.crates[1], &crates.crates[8]] {
        assert_eq!(lib.edition, blaze_surface::Edition::E2024);
        assert_eq!(lib.implicit.prelude.module(), "blaze_2026_11");
    }
    assert!(crates.refused.is_empty(), "with the cut, nothing is refused");
    let (target_syn, pm, side_core, side_syn) = (&crates.crates[5], &crates.crates[6], &crates.crates[7], &crates.crates[11]);
    assert_eq!(side_syn.origin, Origin::Unit(UnitId(3)));
    assert_eq!(side_core.origin, Origin::Toolchain { unit: 0, krate: 0 });
    assert_eq!(side_core.root.as_str(), "/macro/toolchain/0/core/src/lib.rs", "never the target side's `/toolchain/0/`");
    assert_eq!(pm.deps.as_slice(), [("syn", 11), ("core", 7), ("alloc", 8), ("std", 9), ("proc_macro", 10)]);
    assert_eq!(side_syn.deps.as_slice(), [("core", 7), ("alloc", 8), ("std", 9), ("proc_macro", 10)]);
    assert_eq!(crates.crates[4].deps.as_slice(), [("pm", 6), ("syn", 5)], "the target side is unchanged");
    assert_ne!(side_syn.key, target_syn.key, "the macro side's syn is another crate than the target's");
    assert_ne!(side_core.key, crates.crates[0].key, "one pack on two sides: two keys (rule 21)");
    assert!(side_syn.cfg.contains(&("target_arch", Some("wasm32"))) && !side_syn.cfg.contains(&("unix", None)), "the macro side's cfg is wasm32-wasip1's");
    assert!(target_syn.cfg.contains(&("unix", None)));
    let keys: std::collections::BTreeSet<_> = crates.crates.iter().map(|c| c.key).collect();
    assert_eq!(keys.len(), crates.crates.len(), "every crate's key is its own");

    // No wasm32-wasip1 cut: the list is made; the normal member `app` and its target-side
    // `syn` are crates as before, and the member proc macro alone is refused by name.
    let bytes = toolchain_with(false);
    let view = ToolchainView::open(&bytes, ToolchainView::id_of_bytes(&bytes)).expect("its own id");
    let g2 = g();
    let crates = unit_crates(&g2, &lock, &members, view, TRIPLE, a()).expect("the list is made: one crate's refusal is that crate's");
    let names: Vec<&str> = crates.crates.iter().map(|c| c.name).collect();
    assert_eq!(names, ["core", "alloc", "std", "proc_macro", "app", "syn", "pm"]);
    assert_eq!(crates.crates[4].deps.as_slice(), [("pm", 6), ("syn", 5)]);
    assert_eq!(crates.refusal(4), None, "the normal member is not refused");
    assert!(crates.crates[6].deps.is_empty(), "the refused proc macro is given no host crates");
    assert_eq!(
        crates.refused.as_slice(),
        [RefusedCrate { krate: 6, why: UnitsError::NoMacroToolchain { krate: "pm", target: MACRO } }]
    );
    assert_eq!(crates.refusal(6), Some(&UnitsError::NoMacroToolchain { krate: "pm", target: MACRO }));
}

#[test]
fn toolchain_crate_accepts_blaze_edition_and_rejects_unknown_edition() {
    let mk_manifest = |ecs_edition: &'static str| -> Vec<u8> {
        let krate = |name: &'static str, edition: &'static str, role: Role, digest: u8| CrateIn {
            name,
            version: "0.0.0",
            edition,
            lib: name,
            root: "src/lib.rs",
            dir: name,
            role,
            pack_kind: 3,
            pack_len: 1,
            pack: [digest; 32],
        };
        let crates = [
            krate("core", "2024", Role::Core, 1),
            krate("alloc", "2024", Role::Alloc, 2),
            krate("std", "2024", Role::Std, 3),
            krate("proc_macro", "2024", Role::ProcMacro, 4),
            krate("blaze_ecs", ecs_edition, Role::Library, 5),
            krate("bstd", "blaze-2026.11", Role::Bstd, 6),
        ];
        let lib = |krate: u32, deps: &'static [(&'static str, u32)]| UnitIn {
            krate,
            kind: ToolchainKind::Lib,
            for_host: false,
            root: "src/lib.rs",
            features: &[],
            deps,
            sysroot: blaze_toolchain::ImplicitSysroot::Core,
        };
        let units = [
            lib(0, &[]),
            lib(1, &[("core", 0)]),
            lib(2, &[("alloc", 1), ("core", 0)]),
            lib(3, &[("core", 0), ("std", 2)]),
            lib(4, &[("core", 0)]),
            lib(5, &[("core", 0), ("blaze_ecs", 4)]),
        ];
        let cfg = [("target_os", Some("linux")), ("unix", None)];
        let target = TargetIn { triple: TRIPLE, units: &units, cfg: &cfg };
        blaze_toolchain::record::write(&crates, &[target], a()).expect("manifest").to_vec()
    };

    let lock = Lock::read(LOCK.as_bytes(), a()).expect("the lock");
    let members = [member(0)];
    let mut app = unit(0, "app", UnitKind::Lib, false, &[]);
    app.edition = PackageEdition::of_manifest("blaze-2026.11").expect("blaze edition");
    let g = graph(std::vec![app]);

    let ok_bytes = mk_manifest("blaze-2026.11");
    let ok_view = ToolchainView::open(&ok_bytes, ToolchainView::id_of_bytes(&ok_bytes)).expect("view");
    let crates = unit_crates(&g, &lock, &members, ok_view, TRIPLE, a()).expect("blaze-2026.11 toolchain crate accepted");
    let ecs = crates.crates.iter().find(|c| c.name == "blaze_ecs").expect("blaze_ecs in toolchain crates");
    assert_eq!(ecs.edition, blaze_surface::Edition::E2024);
    assert!(matches!(ecs.implicit.prelude, blaze_unit_graph::Prelude::Blaze(_)));

    let bad_bytes = mk_manifest("1999");
    let bad_view = ToolchainView::open(&bad_bytes, ToolchainView::id_of_bytes(&bad_bytes)).expect("view");
    let err = unit_crates(&g, &lock, &members, bad_view, TRIPLE, a()).err();
    assert_eq!(err, Some(UnitsError::ToolchainEdition { krate: "blaze_ecs", written: "1999", error: edition::NoEdition::Unknown }));
}
