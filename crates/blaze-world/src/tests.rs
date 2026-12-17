//! A small workspace made into the names library's inputs: two members (one of the blaze
//! edition), a renamed dependency, a dev-dependency that must not reach the library, a proc
//! macro whose host-side dependency is not followed, a build script's cfg joined or counted
//! missing; the same graph listed in another order gives byte-equal inputs.

use std::boxed::Box as StdBox;
use std::collections::BTreeMap as StdMap;
use std::string::{String as StdString, ToString};
use std::vec::Vec as StdVec;
use std::{format, vec};

use blaze_build_script::Outputs;
use blaze_build_script::guarded::GuardedVec;
use blaze_build_script::instr::OutputLimits;
use blaze_build_script::outputs::{FileLimits, OutputsRef};
use blaze_fetch::PackView;
use blaze_manifest::lock::{Lock, LockId};
use blaze_own::{Alloc, Bump, cap::Vec};
use blaze_scope::task::Serial;
use blaze_toolchain::Shelf;
use blaze_unit_graph::{CfgAtom, Resolver, Scratch, StdIs, Text, Unit, UnitDep, UnitGraph, UnitId, UnitKind};
use edition::{BlazeEdition, Edition as Syntax, PackageEdition};

use crate::{Listed, Packages, Place, Script, Toolchain, Tree, World, WorldError, joined, open_list, world};

fn g() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

fn b() -> Bump<'static> {
    blaze_own::testing::bump()
}

use crate::fixture::pack;

/// A shelf in memory, by hex name.
struct Memory(StdMap<StdString, StdVec<u8>>);

impl Shelf for Memory {
    type Error = &'static str;
    type Bytes = StdVec<u8>;
    fn at(&self) -> blaze_toolchain::shelf::ShelfAt {
        blaze_toolchain::shelf::ShelfAt::Elsewhere
    }
    fn size(&mut self, name: &str) -> Result<Option<u64>, &'static str> {
        Ok(self.0.get(name).map(|b| match u64::try_from(b.len()) {
            Ok(len) => len,
            Err(err) => panic!("fixture length: {err:?}"),
        }))
    }
    fn read(&mut self, name: &str, _size: u64) -> Result<StdVec<u8>, &'static str> {
        self.0.get(name).cloned().ok_or("gone")
    }
}

const TRIPLE: &str = "aarch64-apple-darwin";

/// core, alloc, std, proc_macro (one pack) and bstd (another), all target-side.
fn toolchain(needs: crate::Needs) -> &'static Toolchain<'static, StdVec<u8>> {
    toolchain_of(needs, "#![no_std]\npub mod prelude { pub mod rust_2021 {} pub mod rust_2024 {} }", &[("target_os", Some("macos")), ("unix", None)])
}

fn toolchain_of(needs: crate::Needs, std: &str, cfg: &'static [(&'static str, Option<&'static str>)]) -> &'static Toolchain<'static, StdVec<u8>> {
    let (id, files) = crate::fixture::shelf(TRIPLE, std, cfg, blaze_own::testing::heap().alloc());
    let tc = Toolchain::open(&mut Memory(files.into_iter().collect()), id, TRIPLE, needs, b()).unwrap_or_else(|e| panic!("{e}"));
    StdBox::leak(StdBox::new(tc))
}

/// The crate list of `graph` over the fixture's toolchain ([`toolchain`]'s, target side only),
/// its members placed by `store`.
fn listed_or(graph: &'static UnitGraph<'static>, lock: &'static Lock<'static>, store: &mut Store) -> Result<&'static Listed<'static, StdVec<u8>>, WorldError<'static>> {
    let (id, files) = crate::fixture::shelf(TRIPLE, crate::fixture::STD, &[("target_os", Some("macos")), ("unix", None)], blaze_own::testing::heap().alloc());
    let listed = open_list(&mut Memory(files.into_iter().collect()), id, TRIPLE, graph, lock, store, b())?;
    Ok(StdBox::leak(StdBox::new(listed)))
}

fn listed(graph: &'static UnitGraph<'static>, lock: &'static Lock<'static>, store: &mut Store) -> &'static Listed<'static, StdVec<u8>> {
    listed_or(graph, lock, store).unwrap_or_else(|e| panic!("{e}"))
}

/// The workspace's lock: two members, four registry packages.
const LOCK: &str = r#"version = 4

[[package]]
name = "app"
version = "0.1.0"
dependencies = ["derive_it", "testkit", "util"]

[[package]]
name = "blz"
version = "0.1.0"
dependencies = ["app"]

[[package]]
name = "derive_it"
version = "1.0.0"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "0000000000000000000000000000000000000000000000000000000000000000"
dependencies = ["helper"]

[[package]]
name = "helper"
version = "1.0.0"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "0000000000000000000000000000000000000000000000000000000000000000"

[[package]]
name = "testkit"
version = "1.0.0"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "0000000000000000000000000000000000000000000000000000000000000000"

[[package]]
name = "util"
version = "1.0.0"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "0000000000000000000000000000000000000000000000000000000000000000"
"#;

pub(crate) fn t(s: &str) -> Text<'static> {
    Text::from_str_in(s, g())
}

/// One unit as the unit graph makes it.
pub(crate) fn unit(lock: &Lock<'static>, name: &str, kind: UnitKind<'static>, for_host: bool, edition: PackageEdition, deps: &[(&str, u32)], build_script: Option<u32>) -> Unit<'static> {
    let Some(package) = lock.named(name).next() else { panic!("in the lock") };
    let mut cfg = with alloc = g() {
        Scratch::from_iter([CfgAtom::flag("debug_assertions", g()), CfgAtom::pair("target_os", "macos", g()), CfgAtom::flag("unix", g())])
    };
    if kind == UnitKind::ProcMacro {
        cfg.push(CfgAtom::flag("proc_macro", g()));
    }
    if name == "util" {
        cfg.push(CfgAtom::pair("feature", "std", g()));
    }
    let features = with alloc = g() { Scratch::from_iter((name == "util").then(|| t("std"))) };
    let deps = with alloc = g() { Scratch::from_iter(deps.iter().map(|(n, u)| UnitDep { name: t(n), unit: UnitId(*u) })) };
    let crate_name = name.replace('-', "_");
    let root = if kind == UnitKind::BuildScript { "build.rs" } else { "src/lib.rs" };
    Unit {
        package,
        name: t(name),
        version: t(if lock.package(package).source_text.is_empty() { "0.1.0" } else { "1.0.0" }),
        kind,
        for_host,
        feature_side: if for_host { blaze_unit_graph::HostFeatureSide::Host } else { blaze_unit_graph::HostFeatureSide::Target },
        edition,
        crate_name: t(&crate_name),
        root: t(root),
        features,
        cfg,
        deps,
        build_script: build_script.map(UnitId),
        links: None,
    }
}

const RUST21: PackageEdition = PackageEdition { syntax: Syntax::Edition2021, blaze: None };
const BLAZE: PackageEdition = PackageEdition { syntax: Syntax::Edition2024, blaze: Some(BlazeEdition::Blaze2026_11) };

/// The graph, its units listed in the order `order` gives (a permutation of 0..9).
fn graph(lock: &Lock<'static>, order: &[u32; 9]) -> &'static UnitGraph<'static> {
    // By fixed id: 0 util (lib), 1 util's build script, 2 helper (host lib), 3 derive_it
    // (proc macro), 4 testkit, 5 app (lib), 6 app's tests, 7 blz (lib), 8 helper for the
    // target (not depended on by anything held: a crate of its own, deduplicated by nothing).
    let fixed: [Unit<'static>; 9] = [
        unit(lock, "util", UnitKind::Lib, false, RUST21, &[], Some(1)),
        unit(lock, "util", UnitKind::BuildScript, true, RUST21, &[], None),
        unit(lock, "helper", UnitKind::Lib, true, RUST21, &[], None),
        unit(lock, "derive_it", UnitKind::ProcMacro, true, RUST21, &[("helper", 2)], None),
        unit(lock, "testkit", UnitKind::Lib, false, RUST21, &[], None),
        unit(lock, "app", UnitKind::Lib, false, RUST21, &[("derive_it", 3), ("u", 0)], None),
        unit(lock, "app", UnitKind::Test { bin: None }, false, RUST21, &[("app", 5), ("derive_it", 3), ("testkit", 4), ("u", 0)], None),
        unit(lock, "blz", UnitKind::Lib, false, BLAZE, &[("app", 5)], None),
        unit(lock, "helper", UnitKind::Lib, false, RUST21, &[], None),
    ];
    // `order[i]` is the fixed unit listed at position i; ids are remapped to positions.
    let mut at = [0u32; 9];
    for (i, f) in order.iter().enumerate() {
        at[crate::index(*f)] = match u32::try_from(i) {
            Ok(position) => position,
            Err(err) => panic!("fixture position: {err:?}"),
        };
    }
    fixture_graph(order.iter().map(|f| {
        let mut u = fixed[crate::index(*f)].clone();
        for d in u.deps.iter_mut() {
            d.unit = UnitId(at[d.unit.index()]);
        }
        u.build_script = u.build_script.map(|b| UnitId(at[b.index()]));
        u
    }))
}

/// Collect only at the unit graph boundary, which owns its vectors in the graph allocator.
pub(crate) fn fixture_graph(units: impl IntoIterator<Item = Unit<'static>>) -> &'static UnitGraph<'static> {
    with alloc = g() {
        StdBox::leak(StdBox::new(UnitGraph {
            units: Scratch::from_iter(units),
            resolver: Resolver::V2,
            meta: Scratch::from_iter([]),
            left_out: Scratch::from_iter([]),
        }))
    }
}

/// The checkout: each member's files.
struct Files(StdMap<&'static str, &'static str>);

impl Tree for Files {
    fn file(&self, path: &str) -> Option<&[u8]> {
        self.0.get(path).map(|t| t.as_bytes())
    }
}

fn checkout() -> &'static Files {
    let mut m = StdMap::new();
    m.insert("app/src/lib.rs", "pub use u::thing;\npub mod inner;\n#[cfg(feature = \"x\")]\npub mod off;\n");
    m.insert("app/src/inner.rs", "pub fn f() {}\n");
    m.insert("blz/src/lib.rs", "pub use app::inner;\n");
    StdBox::leak(StdBox::new(Files(m)))
}

/// The store: one record per registry package, each a crate's files at its top.
struct Store {
    lock: &'static Lock<'static>,
    packs: StdMap<&'static str, &'static [u8]>,
    asked: StdVec<StdString>,
    /// Where the member `app` is in the checkout.
    app_dir: &'static str,
}

impl Packages<'static> for Store {
    fn place(&mut self, package: LockId) -> Result<Place<'static>, WorldError<'static>> {
        let name: &'static str = StdBox::leak(self.lock.package(package).name.as_str().to_string().into_boxed_str());
        self.asked.push(name.to_string());
        match name {
            "app" => Ok(Place::Checkout { dir: self.app_dir }),
            "blz" => Ok(Place::Checkout { dir: "blz" }),
            _ => match self.packs.get(name) {
                Some(bytes) => match PackView::open_verified(bytes) {
                    Ok(view) => Ok(Place::Pack { view, dir: "" }),
                    Err(err) => panic!("a pack: {err:?}"),
                },
                None => Err(WorldError::PathNotPlaced { package: name }),
            },
        }
    }
}

fn store(lock: &'static Lock<'static>) -> Store {
    let mut packs: StdMap<&'static str, &'static [u8]> = StdMap::new();
    for (name, text) in [
        // util reads a file of its own by the root it sees (D96): `/package/src/more.rs`; and
        // one named by what `file!()` gives it: `/package/src/util-1.0.0/src/lib.rs`.
        (
            "util",
            "pub fn thing() {}\n#[rustc_builtin_macro]\nmacro_rules! include { () => {} }\n#[rustc_builtin_macro]\nmacro_rules! concat { () => {} }\n#[rustc_builtin_macro]\nmacro_rules! env { () => {} }\n#[rustc_builtin_macro]\nmacro_rules! file { () => {} }\ninclude!(concat!(env!(\"CARGO_MANIFEST_DIR\"), \"/src/more.rs\"));\ninclude!(concat!(env!(\"CARGO_MANIFEST_DIR\"), \"/src/\", file!()));\n#[rustc_builtin_macro]\nmacro_rules! line { () => {} }\n#[rustc_builtin_macro]\nmacro_rules! column { () => {} }\n#[rustc_builtin_macro]\nmacro_rules! module_path { () => {} }\n  #[warn(unused)]  include!(concat!(env!(\"CARGO_MANIFEST_DIR\"), \"/src/\", module_path!(), \"-\", line!(), \"-\", column!(), \".rs\"));\n",
        ),
        ("helper", "pub fn help() {}\n"),
        ("derive_it", "extern crate proc_macro;\n#[proc_macro_derive(It)]\npub fn it(_: proc_macro::TokenStream) -> proc_macro::TokenStream { loop {} }\n"),
        ("testkit", "pub fn check() {}\n"),
    ] {
        let p = crate::fixture::registry_pack(
            &[("src/lib.rs", text), ("src/more.rs", "pub fn more() {}\n"), ("src/util-1.0.0/src/lib.rs", "pub fn named() {}\n"), ("src/util-18-20.rs", "pub fn placed() {}\n")],
            blaze_own::testing::heap().alloc(),
        );
        packs.insert(name, StdBox::leak(p.into_boxed_slice()));
    }
    Store { lock, packs, asked: vec![], app_dir: "app" }
}

/// A script's outputs record: cfg `has_atomics`, the env pair `VERSION` = `version` and one
/// generated file `gen.rs` holding `file`.
fn scripts(file: &str, version: &str) -> OutputsRef<'static> {
    let printed = format!("cargo:rustc-cfg=has_atomics\ncargo:rustc-env=VERSION={version}\n");
    let out_dir = "/target/debug/build/util-0123456789abcdef/out";
    let mut out = Outputs::read(printed.as_bytes(), out_dir, OutputLimits::DEFAULT, g()).unwrap_or_else(|e| panic!("{e:?}"));
    out.add_file("gen.rs", file.as_bytes(), FileLimits::DEFAULT, g()).unwrap_or_else(|e| panic!("{e:?}"));
    let mut bytes = GuardedVec::new_in(g());
    out.encode_into(&mut bytes);
    let bytes: &'static [u8] = b().alloc_slice_copy(&bytes);
    OutputsRef::open(bytes).unwrap_or_else(|e| panic!("{e:?}"))
}

fn lock() -> &'static Lock<'static> {
    match Lock::read(LOCK.as_bytes(), g()) {
        Ok(lock) => StdBox::leak(StdBox::new(lock)),
        Err(err) => panic!("the lock reads: {err:?}"),
    }
}

fn made(order: &[u32; 9]) -> World<'static> {
    let lock = lock();
    let graph = graph(lock, order);
    let mut store = store(lock);
    let listed = listed(graph, lock, &mut store);
    world(graph, lock, listed, &mut store, checkout(), b()).unwrap_or_else(|e| panic!("{e}"))
}

fn by_name<'w>(w: &'w World<'static>, name: &str) -> StdVec<&'w crate::Crate<'static>> {
    w.crates.iter().filter(|c| c.input.name == name).collect()
}

const IN_ORDER: [u32; 9] = [0, 1, 2, 3, 4, 5, 6, 7, 8];

#[test]
fn graphs_bypassing_manifest_layout_still_obey_blaze_editions() {
    let lock = lock();
    let mut store = store(lock);
    for blaze in BlazeEdition::ALL {
        let edition = PackageEdition { syntax: blaze.rust(), blaze: Some(blaze) };
        for (kind, script) in [(UnitKind::BuildScript, None), (UnitKind::ProcMacro, None), (UnitKind::Lib, Some(1))] {
            let is_macro = kind == UnitKind::ProcMacro;
            let host = kind != UnitKind::Lib;
            let member = unit(lock, "util", kind, host, edition, &[], script);
            // A Rust script row alone is legal. The Blaze library's edge must fail.
            let build = script.map(|_| unit(lock, "util", UnitKind::BuildScript, true, RUST21, &[], None));
            let graph = fixture_graph(core::iter::once(member).chain(build));
            let Err(error) = listed_or(graph, lock, &mut store) else { panic!("forbidden Blaze unit") };
            if is_macro {
                assert!(matches!(error, WorldError::BlazeEditionProcMacro { package: "util" }));
            } else {
                assert!(matches!(error, WorldError::BlazeEditionBuildScript { package: "util" }));
            }
        }
    }
}

#[test]
fn a_proc_macro_harness_cannot_lose_its_blaze_edition_to_the_rust_prelude() {
    let lock = lock();
    let mut store = store(lock);
    for blaze in BlazeEdition::ALL {
        let edition = PackageEdition { syntax: blaze.rust(), blaze: Some(blaze) };
        let graph = fixture_graph([
            unit(lock, "app", UnitKind::ProcMacro, true, RUST21, &[], None),
            unit(lock, "app", UnitKind::Test { bin: None }, true, edition, &[], None),
        ]);
        assert!(matches!(listed_or(graph, lock, &mut store), Err(WorldError::BlazeEditionProcMacro { package: "app" })));
    }
}

#[test]
fn macro_side_shelf_rejects_a_blaze_proc_macro_before_opening_its_pack() {
    use blaze_toolchain::record::{CrateIn, TargetIn, UnitIn};
    use blaze_toolchain::{ImplicitSysroot, Role, ToolchainView, UnitKind as Kind};

    let row = |name: &'static str, role| CrateIn {
        name, version: "1", edition: "2024", lib: name, root: "lib.rs", dir: name,
        role, pack_kind: 3, pack_len: 0, pack: [0; 32],
    };
    let crates = [
        row("core", Role::Core), row("alloc", Role::Alloc), row("std", Role::Std),
        row("proc_macro", Role::ProcMacro), row("bstd", Role::Bstd),
        CrateIn { edition: "blaze-2027", ..row("derive", Role::Library) },
    ];
    let lib = |krate| UnitIn {
        krate, kind: Kind::Lib, for_host: false, root: "lib.rs", features: &[], deps: &[], sysroot: ImplicitSysroot::None,
    };
    let target = [lib(0), lib(1), lib(2), lib(3), lib(4)];
    let side = [
        lib(0), lib(1), UnitIn { deps: &[("derive", 4)], ..lib(2) }, lib(3),
        UnitIn { kind: Kind::ProcMacro, for_host: true, ..lib(5) },
    ];
    let targets = [
        TargetIn { triple: TRIPLE, units: &target, cfg: &[] },
        TargetIn { triple: blaze_scope::units::MACRO_TARGET, units: &side, cfg: &[] },
    ];
    let bytes: &'static [u8] = StdBox::leak(crate::fixture::manifest_bytes(&crates, &targets, g()).into_boxed_slice());
    let view = match ToolchainView::open(bytes, ToolchainView::id_of_bytes(bytes)) {
        Ok(value) => value,
        Err(err) => panic!("manifest: {err:?}"),
    };
    let lock = lock();
    let graph = fixture_graph([
        unit(lock, "blz", UnitKind::ProcMacro, true, RUST21, &[], None),
        unit(lock, "app", UnitKind::Lib, false, RUST21, &[("blz", 0)], None),
    ]);
    let result = crate::crate_list(graph, lock, view, TRIPLE, &mut store(lock), g());
    assert!(matches!(result, Err(WorldError::BlazeEditionProcMacro { package: "derive" })));
}

#[test]
fn member_and_fetched_library_keep_their_own_blaze_editions() {
    let lock = lock();
    let mut store = store(lock);
    for blaze in BlazeEdition::ALL {
        let edition = PackageEdition { syntax: blaze.rust(), blaze: Some(blaze) };
        let graph = fixture_graph([
            unit(lock, "util", UnitKind::Lib, false, edition, &[], None),
            unit(lock, "app", UnitKind::Lib, false, BLAZE, &[("u", 0)], None),
        ]);
        let list = listed(graph, lock, &mut store);
        let w = world(graph, lock, list, &mut store, checkout(), b()).unwrap_or_else(|e| panic!("{e}"));
        for (name, expected) in [("util", blaze), ("app", BlazeEdition::Blaze2026_11)] {
            let Some(krate) = w.crates.iter().find(|c| c.input.name == name) else { panic!("library") };
            let input = &krate.input;
            assert_eq!(input.implicit.std.blaze_edition(), Some(expected));
            assert_eq!(input.implicit.prelude, blaze_unit_graph::Prelude::Blaze(expected));
        }
    }
}

#[test]
fn the_inputs_hold_what_each_unit_is_given() {
    let w = made(&IN_ORDER);
    let names: StdVec<&str> = w.crates.iter().map(|c| c.input.name).collect();
    // The toolchain first (proc_macro for derive_it, bstd for blz), then the list's units: no
    // build script, no host-side helper (a dependency's proc macro is kept without its
    // dependencies), no target-side helper (unit 8: no member reaches it); the test target is a
    // crate of its own beside its library (a `check` answers for its names too).
    assert_eq!(&names[..5], ["core", "alloc", "std", "proc_macro", "bstd"]);
    let mut held: StdVec<&str> = names[5..].to_vec();
    held.sort();
    assert_eq!(held, ["app", "app", "blz", "derive_it", "testkit", "util"]);
    assert_eq!(w.crate_of_unit[1], None, "a build script is no crate");
    assert_eq!(w.crate_of_unit[2], None, "the proc macro's host-side helper is no crate");
    let Some(lib) = w.crate_of_unit[5] else { panic!("the library is a crate") };
    let Some(test) = w.crate_of_unit[6] else { panic!("a test target is a crate") };
    assert_ne!(lib, test);
    let tested: StdVec<&str> = w.crates[crate::index(test)].input.deps.iter().map(|(n, _)| *n).collect();
    assert!(tested.contains(&"app") && tested.contains(&"testkit"), "the test target reaches its library and its dev-dependency: {tested:?}");

    let app = &w.crates[crate::index(lib)];
    let deps: StdVec<(&str, &str)> = app.input.deps.iter().map(|(n, i)| (*n, w.crates[*i].input.name)).collect();
    // The rename is the extern name; the dev-dependency is not there.
    assert_eq!(deps, [("derive_it", "derive_it"), ("u", "util")]);
    assert_eq!(app.input.implicit.std, StdIs::Rust);
    assert_eq!(app.input.root, "/0/app/src/lib.rs");
    assert_eq!(app.input.shown_from, "/0/app/");
    assert_eq!(app.input.cfg, [("debug_assertions", None), ("target_os", Some("macos")), ("unix", None)]);

    let blz = by_name(&w, "blz")[0];
    assert!(matches!(blz.input.implicit.std, StdIs::Bstd(_)), "a blaze-edition member's `std` is bstd");
    for (krate, expected) in [(app, false), (blz, true)] {
        assert_eq!(krate.forces_cap_prelude(), expected);
        assert_eq!(krate.forces_auto_drop_with(), expected);
        assert_eq!(krate.forces_native_entry_and_test(), expected);
        assert_eq!(krate.forces_comptime_type_position(), expected);
        assert_eq!(krate.forces_safe_defaults(), expected);
        assert_eq!(krate.forces_explicit_effects(), expected);
        assert_eq!(krate.forces_single_canonical_syntax(), expected);
        assert_eq!(krate.forces_checked_arith(), expected);
        assert_eq!(krate.forces_named_ambiguous_args(), expected);
        assert_eq!(krate.denies_glob_imports(), expected);
        assert_eq!(krate.forces_witness_diagnostics(), expected);
    }
    assert_eq!(w.sysroot.bstd.map(|c| w.crates[c.index()].input.name), Some("bstd"));
    assert_eq!(w.sysroot.std.map(|c| w.crates[c.index()].input.name), Some("std"));

    let pm = by_name(&w, "derive_it")[0];
    assert!(pm.proc_macro && pm.input.implicit.proc_macro);
    let deps: StdVec<(&str, &str)> = pm.input.deps.iter().map(|(n, i)| (*n, w.crates[*i].input.name)).collect();
    assert_eq!(deps, [("proc_macro", "proc_macro")], "a proc macro gets `proc_macro`, not its host-side dependencies");
    assert!(pm.input.cfg.contains(&("proc_macro", None)));

    let util = by_name(&w, "util")[0];
    assert!(matches!(util.script, Script::Read { .. }), "its build script's record is read by its tasks");
    assert!(util.input.script.is_none(), "the world holds no script record (D115 (B))");
    assert!(util.input.cfg.contains(&("feature", Some("std"))));
    assert_eq!(util.input.features, ["std"]);
    assert!(util.input.root.ends_with("/src/lib.rs") && !util.input.root.starts_with("/0/"));
}

/// D115 (B): the crate's task joins its script's outputs: the `rustc-cfg` atom joins the unit's
/// cfg and the record is the input's (`env!`, `include!`); the key is the world's, unmoved.
/// Expected: `test tests::a_build_scripts_cfg_joins_its_library_at_task_time ... ok`.
/// Control: drop `cfg.extend(outputs.cfgs())` in `joined`: "the joined input lacks the script's cfg".
#[test]
fn a_build_scripts_cfg_joins_its_library_at_task_time() {
    let w = made(&IN_ORDER);
    let util = by_name(&w, "util")[0];
    assert!(matches!(util.script, Script::Read { .. }));
    assert!(!util.input.cfg.contains(&("has_atomics", None)), "the world's input holds no script atom");
    let input = joined(&util.input, scripts("pub fn made() {}\n", "1"), b());
    assert!(input.cfg.contains(&("has_atomics", None)), "the joined input lacks the script's cfg");
    assert!(util.input.cfg.iter().all(|atom| input.cfg.contains(atom)), "the join dropped a unit atom");
    assert!(input.cfg.windows(2).all(|pair| pair[0] < pair[1]), "the joined cfg is not sorted and each once");
    // The record is the task's input: its generated file and env pair are what expansion reads.
    let record = input.script.unwrap_or_else(|| panic!("the joined input has no script record"));
    assert_eq!(record.file("gen.rs"), Some(blaze_build_script::outputs::OutFileRef::Inline(&b"pub fn made() {}\n"[..])));
    assert_eq!(record.env().collect::<StdVec<_>>(), [("VERSION", "1")]);
    assert_eq!(input.key, util.input.key, "the join moved the crate's key");
    // Only a crate with a script reads one.
    assert_eq!(by_name(&w, "app")[0].script, Script::None);
}

/// std's build script (library/std/build.rs:80) prints `cargo:rustc-cfg=backtrace_in_libstd` on
/// every target, and std's backtrace module (library/backtrace/src/symbolize/gimli.rs:21..26)
/// picks `mod mystd` or `extern crate std as mystd` by it. The Reference, "Conditional
/// compilation", "Set configuration options": options are set by the compiler from the build's
/// inputs; a build script's `rustc-cfg` is such an input. Until the script runs, the interim
/// table gives std, and only std, the atom (toolchain.rs `STD_SCRIPT_CFG`).
#[test]
fn std_carries_its_build_script_cfg() {
    let tc = toolchain(crate::Needs { std: true, bstd: false, proc_macro: false, test: false });
    let std = &tc.crates()[tc.std().unwrap_or_else(|| panic!("no std"))];
    assert!(std.cfg.contains(&("backtrace_in_libstd", None)), "std's cfg: {:?}", std.cfg);
    let core = &tc.crates()[tc.core().unwrap_or_else(|| panic!("no core"))];
    assert!(!core.cfg.contains(&("backtrace_in_libstd", None)), "core's cfg: {:?}", core.cfg);
    // All three supported native host targets carry `backtrace_in_libstd` for std.
    for triple in ["aarch64-apple-darwin", "aarch64-unknown-linux-gnu", "x86_64-unknown-linux-gnu"] {
        assert_eq!(crate::toolchain::std_script_cfg_for_test(triple), Some(&["backtrace_in_libstd"][..]), "missing STD_SCRIPT_CFG row for {triple}");
    }
}

#[test]
fn open_without_std_backtrace_strips_symbolizer_and_keeps_core_key() {
    use blaze_toolchain::ImplicitSysroot;
    use blaze_toolchain::record::{CrateIn, Role, TargetIn, UnitIn};

    let alloc = blaze_own::testing::heap().alloc();
    let library = pack(
        &[
            ("core/src/lib.rs", crate::fixture::CORE),
            ("alloc/src/lib.rs", "#![no_std]\npub mod vec {}"),
            ("std/src/lib.rs", crate::fixture::STD),
            ("proc_macro/src/lib.rs", "#![no_std]\npub struct TokenStream;"),
            ("bstd/src/lib.rs", "#![no_std]\npub mod prelude { pub mod blaze_2026_11 {} }"),
            ("addr2line/src/lib.rs", "#![no_std]"),
            ("gimli/src/lib.rs", "#![no_std]"),
            ("object/src/lib.rs", "#![no_std]"),
            ("miniz_oxide/src/lib.rs", "#![no_std]"),
            ("rustc_demangle/src/lib.rs", "#![no_std]"),
        ],
        alloc,
    );
    let Some(digest) = blaze_toolchain::shelf::pack_digest(&library) else { panic!("pack footer") };
    let pack_len = match u64::try_from(library.len()) {
        Ok(len) => len,
        Err(err) => panic!("fixture length: {err:?}"),
    };
    let row = |name: &'static str, dir: &'static str, role: Role| CrateIn {
        name,
        version: "1.0.0",
        edition: "2024",
        lib: name,
        root: "src/lib.rs",
        dir,
        role,
        pack_kind: 3,
        pack_len,
        pack: digest,
    };
    let crates = [
        row("core", "core", Role::Core),
        row("alloc", "alloc", Role::Alloc),
        row("std", "std", Role::Std),
        row("proc_macro", "proc_macro", Role::ProcMacro),
        row("bstd", "bstd", Role::Bstd),
        row("addr2line", "addr2line", Role::Library),
        row("gimli", "gimli", Role::Library),
        row("object", "object", Role::Library),
        row("miniz_oxide", "miniz_oxide", Role::Library),
        row("rustc_demangle", "rustc_demangle", Role::Library),
    ];
    let units = [
        UnitIn { krate: 0, kind: blaze_toolchain::UnitKind::Lib, for_host: false, root: "src/lib.rs", features: &[], deps: &[], sysroot: ImplicitSysroot::None },
        UnitIn { krate: 1, kind: blaze_toolchain::UnitKind::Lib, for_host: false, root: "src/lib.rs", features: &[], deps: &[("core", 0)], sysroot: ImplicitSysroot::Core },
        UnitIn {
            krate: 2,
            kind: blaze_toolchain::UnitKind::Lib,
            for_host: false,
            root: "src/lib.rs",
            features: &["backtrace", "addr2line", "object", "miniz_oxide", "panic-unwind"],
            deps: &[("alloc", 1), ("core", 0), ("addr2line", 5), ("object", 7), ("miniz_oxide", 8), ("rustc_demangle", 9)],
            sysroot: ImplicitSysroot::Core,
        },
        UnitIn { krate: 3, kind: blaze_toolchain::UnitKind::Lib, for_host: false, root: "src/lib.rs", features: &[], deps: &[("core", 0), ("std", 2)], sysroot: ImplicitSysroot::Core },
        UnitIn { krate: 4, kind: blaze_toolchain::UnitKind::Lib, for_host: false, root: "src/lib.rs", features: &[], deps: &[("alloc", 1), ("core", 0)], sysroot: ImplicitSysroot::Core },
        UnitIn { krate: 5, kind: blaze_toolchain::UnitKind::Lib, for_host: false, root: "src/lib.rs", features: &[], deps: &[("core", 0), ("gimli", 6)], sysroot: ImplicitSysroot::Core },
        UnitIn { krate: 6, kind: blaze_toolchain::UnitKind::Lib, for_host: false, root: "src/lib.rs", features: &[], deps: &[("core", 0)], sysroot: ImplicitSysroot::Core },
        UnitIn { krate: 7, kind: blaze_toolchain::UnitKind::Lib, for_host: false, root: "src/lib.rs", features: &[], deps: &[("core", 0)], sysroot: ImplicitSysroot::Core },
        UnitIn { krate: 8, kind: blaze_toolchain::UnitKind::Lib, for_host: false, root: "src/lib.rs", features: &[], deps: &[("core", 0)], sysroot: ImplicitSysroot::Core },
        UnitIn { krate: 9, kind: blaze_toolchain::UnitKind::Lib, for_host: false, root: "src/lib.rs", features: &[], deps: &[("core", 0)], sysroot: ImplicitSysroot::Core },
    ];
    let target = TargetIn { triple: TRIPLE, cfg: &[("target_os", Some("macos")), ("unix", None)], units: &units };
    let manifest = crate::fixture::manifest_bytes(&crates, &[target], alloc);
    let id = blaze_toolchain::ToolchainView::id_of_bytes(&manifest);
    let mut files = StdMap::new();
    files.insert(blaze_toolchain::Hex::of(&id.0).as_str().to_string(), manifest);
    files.insert(blaze_toolchain::Hex::of(&digest).as_str().to_string(), library);

    let needs = crate::Needs { std: true, bstd: false, proc_macro: true, test: false };
    let full = match Toolchain::open(&mut Memory(files.clone()), id, TRIPLE, needs, b()) {
        Ok(value) => value,
        Err(err) => panic!("open full: {err:?}"),
    };
    let lean = match Toolchain::open_without_std_backtrace(&mut Memory(files), id, TRIPLE, needs, b()) {
        Ok(value) => value,
        Err(err) => panic!("open lean: {err:?}"),
    };

    let full_names: StdVec<&str> = full.crates().iter().map(|c| c.name).collect();
    let lean_names: StdVec<&str> = lean.crates().iter().map(|c| c.name).collect();
    assert!(full_names.contains(&"gimli") && full_names.contains(&"addr2line") && full_names.contains(&"object"));
    assert!(!lean_names.contains(&"gimli"), "lean std must omit gimli: {lean_names:?}");
    assert!(!lean_names.contains(&"addr2line"), "lean std must omit addr2line: {lean_names:?}");
    assert!(!lean_names.contains(&"object"), "lean std must omit object: {lean_names:?}");
    assert!(!lean_names.contains(&"miniz_oxide"), "lean std must omit miniz_oxide: {lean_names:?}");
    assert!(lean_names.contains(&"rustc_demangle"), "non-optional rustc_demangle stays: {lean_names:?}");

    let Some(full_std) = full.std() else { panic!("full std") };
    let full_std = &full.crates()[full_std];
    let Some(lean_std) = lean.std() else { panic!("lean std") };
    let lean_std = &lean.crates()[lean_std];
    assert!(lean_std.cfg.contains(&("backtrace_in_libstd", None)), "backtrace_in_libstd must stay set so symbolize selects mod noop");
    assert!(lean_std.features.contains(&"panic-unwind"), "panic-unwind must stay enabled");
    assert!(!lean_std.features.contains(&"backtrace"), "backtrace feature must be stripped");
    assert!(!lean_std.cfg.contains(&("feature", Some("backtrace"))));
    assert_ne!(full_std.key, lean_std.key, "lean std must get a distinct CrateItemKey (Rule 21)");
    let Some(full_core) = full.core() else { panic!("full core") };
    let Some(lean_core) = lean.core() else { panic!("lean core") };
    assert_eq!(
        full.crates()[full_core].key,
        lean.crates()[lean_core].key,
        "core key must remain identical for Stage::Names sharing"
    );
    let Some(full_alloc) = full.alloc() else { panic!("full alloc") };
    let Some(lean_alloc) = lean.alloc() else { panic!("lean alloc") };
    assert_eq!(
        full.crates()[full_alloc].key,
        lean.crates()[lean_alloc].key,
        "alloc key must remain identical for Stage::Names sharing"
    );
}

/// D115 (B): a script's outputs are a READ of the crate's task (its `Script` record and out in
/// the read list), never in the crate's key: two outputs that differ in a generated file or an
/// env value join to two inputs under ONE key; what moves is the joined input the task reads.
/// Expected: `test tests::a_crates_key_does_not_hold_its_scripts_outputs ... ok`.
#[test]
fn a_crates_key_does_not_hold_its_scripts_outputs() {
    let w = made(&IN_ORDER);
    let util = by_name(&w, "util")[0];
    let first = joined(&util.input, scripts("pub fn made() {}\n", "1"), b());
    let file = joined(&util.input, scripts("pub fn made() { }\n", "1"), b());
    let env = joined(&util.input, scripts("pub fn made() {}\n", "2"), b());
    assert_eq!(first.key, file.key);
    assert_eq!(first.key, env.key);
    assert_eq!(first.key, util.input.key);
    // What the task reads does move (control: the record differs where the inputs differ).
    assert_ne!(first.script.map(|r| r.file("gen.rs")), file.script.map(|r| r.file("gen.rs")));
    assert_ne!(first.script.map(|r| r.env().collect::<StdVec<_>>()), env.script.map(|r| r.env().collect::<StdVec<_>>()));
}

/// Ruling D115 (2): one subject function from the list key's parts; the SIDE tells a target
/// copy's run from a macro-side copy's, so a unit on both sides (a proc macro kept on the target
/// side and reached on the macro side) names two runs, and each crate its own.
/// Expected: `test tests::a_scripts_subject_is_its_crates_side ... ok`.
#[test]
fn a_scripts_subject_is_its_crates_side() {
    let subject = |side, features: &[&str]| crate::script_subject("util", "0.1.0", side, features, g());
    assert_eq!(subject(crate::Side::Target, &["std"]), subject(crate::Side::Target, &["std"]));
    assert_ne!(subject(crate::Side::Target, &["std"]), subject(crate::Side::Macro, &["std"]), "the side left the subject unchanged");
    assert_ne!(subject(crate::Side::Target, &["std"]), subject(crate::Side::Target, &[]), "the features left the subject unchanged");
    // The world names util's run by that function, its side's.
    let w = made(&IN_ORDER);
    let util = by_name(&w, "util")[0];
    assert_eq!(util.script, Script::Read { subject: crate::script_subject(util.package, util.version, util.side, util.input.features, g()) });
}

/// Two units under one crate key that name two runs are refused naming both (built by hand:
/// unreachable through `world`, whose subject is made of the key's parts).
/// Expected: `test tests::two_runs_under_one_crate_key_are_refused ... ok`.
/// Control: `one_script` returning `Ok(())` always: "two runs under one key passed".
#[test]
fn two_runs_under_one_crate_key_are_refused() {
    let target = Script::Read { subject: crate::script_subject("util", "0.1.0", crate::Side::Target, &[], g()) };
    let other = Script::Read { subject: crate::script_subject("util", "0.1.0", crate::Side::Macro, &[], g()) };
    assert!(crate::list::one_script(("util", target), ("util", target)).is_ok());
    match crate::list::one_script(("util", target), ("util_copy", other)) {
        Err(WorldError::ScriptClash { first, second }) => assert_eq!((first, second), ("util", "util_copy")),
        Err(other) => panic!("another refusal: {other}"),
        Ok(()) => panic!("two runs under one key passed"),
    }
}

/// A toolchain crate's key is its identity: the same pack on another target's cfg is another
/// crate, and a changed `std` moves `std`'s key and every unit's implicit key (rule 21). The
/// key holds the pack's digest, so a crate moves when any crate of its pack does (one library
/// pack: a toolchain bump moves them all). Control: the same inputs give equal keys.
#[test]
fn a_toolchain_crates_key_covers_its_target_and_dependencies() {
    let needs = crate::Needs { std: false, bstd: false, proc_macro: true, test: false };
    let std = "#![no_std]\npub mod prelude { pub mod rust_2021 {} pub mod rust_2024 {} }";
    let mac: &[(&str, Option<&str>)] = &[("target_os", Some("macos")), ("unix", None)];
    let linux: &[(&str, Option<&str>)] = &[("target_os", Some("linux")), ("unix", None)];
    let key = |tc: &Toolchain<'static, StdVec<u8>>, role: Option<usize>| {
        let Some(index) = role else { panic!("the role") };
        tc.crates()[index].key
    };
    let (a, same, other_std, other_target) = (toolchain_of(needs, std, mac), toolchain_of(needs, std, mac), toolchain_of(needs, "#![no_std]\npub mod prelude { pub mod rust_2021 {} pub mod rust_2024 {} pub fn added() {} }", mac), toolchain_of(needs, std, linux));
    assert_eq!(key(a, a.std()), key(same, same.std()));
    assert_ne!(key(a, a.std()), key(other_std, other_std.std()), "a changed std left its key unchanged");
    assert_ne!(key(a, a.core()), key(other_target, other_target.core()), "another target's cfg left core's key unchanged");
    let rust = PackageEdition { syntax: Syntax::Edition2021, blaze: None };
    let implicit = |tc| crate::implicit_key(tc, blaze_unit_graph::implicit(rust, &UnitKind::Lib)).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(implicit(a), implicit(same));
    assert_ne!(implicit(a), implicit(other_std), "a changed std left a unit's implicit key unchanged");
}

#[test]
fn the_same_graph_in_any_order_gives_equal_bytes() {
    let mut first = GuardedVec::new_in(g());
    made(&IN_ORDER).write(&mut first);
    let orders: [[u32; 9]; 4] = [[8, 7, 6, 5, 4, 3, 2, 1, 0], [5, 0, 7, 3, 1, 8, 2, 6, 4], [4, 6, 2, 8, 0, 3, 7, 1, 5], [7, 5, 3, 1, 8, 6, 4, 2, 0]];
    for order in &orders {
        let mut other = GuardedVec::new_in(g());
        made(order).write(&mut other);
        assert!(first == other, "order {order:?} gives other inputs");
    }
    // Control: a changed input changes the bytes.
    let mut changed = made(&IN_ORDER);
    let at = changed.crates.iter().position(|c| c.input.name == "util").unwrap_or_else(|| panic!("no util"));
    changed.crates[at].input.cfg = &[];
    let mut other = GuardedVec::new_in(g());
    changed.write(&mut other);
    assert!(first != other);
}

#[test]
fn a_dependency_on_a_unit_not_kept_is_refused_by_name() {
    let lock = lock();
    // app's library made to depend on helper's host-side unit.
    let graph = fixture_graph(graph(lock, &IN_ORDER).units.iter().cloned().enumerate().map(|(i, mut unit)| {
        if i == 5 {
            unit.deps.push(UnitDep { name: t("helper"), unit: UnitId(2) });
        }
        unit
    }));
    let mut store = store(lock);
    match listed_or(graph, lock, &mut store) {
        Err(WorldError::Units(blaze_scope::units::UnitsError::DependencyNotKept { krate, dep, dep_for_host, .. })) => {
            assert_eq!((krate, dep, dep_for_host), ("app", "helper", true))
        }
        Err(other) => panic!("another error: {other}"),
        Ok(_) => panic!("taken"),
    }
}

#[test]
fn an_absent_source_is_an_error_naming_the_package() {
    let lock = lock();
    let graph = graph(lock, &IN_ORDER);
    let mut store = store(lock);
    store.packs.remove("testkit");
    let listed = listed(graph, lock, &mut store);
    match world(graph, lock, listed, &mut store, checkout(), b()) {
        Err(e) => assert!(format!("{e}").contains("testkit"), "{e}"),
        Ok(_) => panic!("taken"),
    }
}

#[test]
fn the_world_resolves() {
    let w = made(&IN_ORDER);
    let inputs = w.inputs(g());
    let names = w.resolve(&inputs, &Serial, b()).unwrap_or_else(|e| panic!("{e}"));
    let app = by_name(&w, "app")[0];
    let Some(at) = w.crates.iter().position(|c| core::ptr::eq(c, app)) else { panic!("app") };
    let Some(c) = names.try_krate(at) else { panic!("missing app names at {at}") };
    // Its root, `inner` from its file, `off` cfg'd out.
    assert_eq!(c.tree.modules.len(), 2, "{:?}", c.tree.notes);
    let errors: usize = c.done.values().map(|r| r.scope.errors.len()).sum();
    assert_eq!(errors, 0, "app's imports all resolve");
}

/// D96 P2 and P3: the command's texts answer each crate's environment (before, `Texts` had no
/// `crate_env` and every `env!` in the command was refused). What a crate SEES as its root never
/// depends on the workspace: a dependency (registry, git, toolchain) sees the one root
/// `/package`; a member sees `/workspace/<member dir>`. The cargo book, "Environment variables
/// Cargo sets for crates": "CARGO_MANIFEST_DIR — The directory containing the manifest of your
/// package." Prints `D96 P2: util sees /package, app sees /workspace/app`.
#[test]
fn a_dependency_sees_the_one_package_root_and_a_member_its_workspace_dir() {
    use blaze_scope::resolve::SourceTexts;
    let w = made(&IN_ORDER);
    let dir = |name: &str| {
        let at = w.crates.iter().position(|c| c.input.name == name).unwrap_or_else(|| panic!("no crate `{name}`"));
        let env = w.texts.crate_env(at).unwrap_or_else(|| panic!("`{name}`: the command's texts give no crate environment"));
        (env.get("CARGO_MANIFEST_DIR"), env.get("CARGO_MANIFEST_PATH"))
    };
    assert_eq!(dir("util"), (Ok(Some("/package")), Ok(Some("/package/Cargo.toml"))));
    assert_eq!(dir("core").0, Ok(Some("/package")), "a toolchain crate is a dependency too");
    assert_eq!(dir("app"), (Ok(Some("/workspace/app")), Ok(Some("/workspace/app/Cargo.toml"))));
    std::println!("D96 P2: util sees /package, app sees /workspace/app");
}

/// D96 P4: `include!(concat!(env!("CARGO_MANIFEST_DIR"), "/src/more.rs"))` in a dependency
/// reads its own `src/more.rs`: an absolute path under the root the crate sees is served from
/// its package, a tracked read (before, any absolute written path was refused as leaving the
/// root). The cargo book: "CARGO_MANIFEST_DIR — The directory containing the manifest of your
/// package"; core `macros/mod.rs`, `include!`: "Parses a file as an expression or an item
/// according to the context." Prints `D96 P4: util read /package/src/more.rs`.
#[test]
fn an_include_under_the_crates_own_root_is_served() {
    let w = made(&IN_ORDER);
    let inputs = w.inputs(g());
    let names = w.resolve(&inputs, &Serial, b()).unwrap_or_else(|e| panic!("{e}"));
    let Some(at) = w.crates.iter().position(|c| c.input.name == "util") else { panic!("util") };
    let Some(c) = names.try_krate(at) else { panic!("missing util names at {at}") };
    let made: StdVec<&str> = c.expansions.values().filter_map(|e| e.made.map(|m| m.text)).collect();
    assert!(made.contains(&"pub fn more( ) { }"), "util's include of its own file by CARGO_MANIFEST_DIR: {made:?}; notes: {:?}", c.notes);
    std::println!("D96 P4: util read /package/src/more.rs");
}

/// D96 (4): `file!()` in a dependency names its file `<name>-<version>/<path>` (here
/// `util-1.0.0/src/lib.rs`), the same in every workspace and saying which crate; util includes
/// `concat!(env!("CARGO_MANIFEST_DIR"), "/src/", file!())`, and only that answer reads its
/// `src/util-1.0.0/src/lib.rs` (`pub fn named`). Before, the item host answered the
/// package-relative `src/lib.rs`, which names `/package/src/src/lib.rs`: no such file. core
/// `macros/mod.rs`, `file!`: "Expands to the file name in which it was invoked." Prints
/// `D96 file!: util-1.0.0/src/lib.rs`.
#[test]
fn file_in_a_dependency_is_its_name_version_and_path() {
    let w = made(&IN_ORDER);
    let inputs = w.inputs(g());
    let names = w.resolve(&inputs, &Serial, b()).unwrap_or_else(|e| panic!("{e}"));
    let Some(at) = w.crates.iter().position(|c| c.input.name == "util") else { panic!("util") };
    let Some(c) = names.try_krate(at) else { panic!("missing util names at {at}") };
    let made: StdVec<&str> = c.expansions.values().filter_map(|e| e.made.map(|m| m.text)).collect();
    assert!(made.contains(&"pub fn named( ) { }"), "util's include by file!(): {made:?}; notes: {:?}", c.notes);
    std::println!("D96 file!: util-1.0.0/src/lib.rs");
}

/// `module_path!()`, `line!()` and `column!()` in eager input at item position have real
/// answers (before, refused: the call lost every name it declared). util's line 18 is
/// `  #[warn(unused)]  include!(concat!(.., module_path!(), "-", line!(), "-", column!(), ".rs"))`:
/// core `macros/mod.rs`: `module_path!` "expands to a string that represents the current
/// module path" (util's root: `util`); `line!`/`column!` give "the first macro invocation
/// leading up to the expansion" (the `include!`, whose path starts at character 20: the
/// attribute and the indent are not the call), "1-based". Only that answer reads
/// `src/util-18-20.rs` (`pub fn placed`). Prints `D96 place: util-18-20.rs`.
#[test]
fn module_path_line_and_column_in_eager_input_are_the_call_s() {
    let w = made(&IN_ORDER);
    let inputs = w.inputs(g());
    let names = w.resolve(&inputs, &Serial, b()).unwrap_or_else(|e| panic!("{e}"));
    let Some(at) = w.crates.iter().position(|c| c.input.name == "util") else { panic!("util") };
    let Some(c) = names.try_krate(at) else { panic!("missing util names at {at}") };
    let made: StdVec<&str> = c.expansions.values().filter_map(|e| e.made.map(|m| m.text)).collect();
    assert!(made.contains(&"pub fn placed( ) { }"), "util's include by module_path!/line!/column!: {made:?}; notes: {:?}", c.notes);
    std::println!("D96 place: util-18-20.rs");
}

/// D96 P3, rule 21: a member sees `/workspace/<its dir>` (`env!("CARGO_MANIFEST_DIR")`,
/// `file!()`), so its directory is an input of everything made for it and must be in its crate
/// key: one member moved from `app` to `crates/app` gets another key, and its dependent `blz`
/// too; a dependency (`util`) keeps its key. Prints `D96 P3: a moved member is another key`.
#[test]
fn a_members_directory_is_in_its_crate_key() {
    let lock = lock();
    let graph = graph(lock, &IN_ORDER);
    let mut here = store(lock);
    let mut moved = store(lock);
    moved.app_dir = "crates/app";
    let (listed_here, listed_moved) = (listed(graph, lock, &mut here), listed(graph, lock, &mut moved));
    let a = world(graph, lock, listed_here, &mut here, checkout(), b()).unwrap_or_else(|e| panic!("{e}"));
    let b = world(graph, lock, listed_moved, &mut moved, checkout(), b()).unwrap_or_else(|e| panic!("{e}"));
    let key = |w: &World<'static>, name: &str| by_name(w, name)[0].input.key;
    assert_ne!(key(&a, "app"), key(&b, "app"), "`app` moved to crates/app kept its key: its directory is not in it");
    assert_ne!(key(&a, "blz"), key(&b, "blz"), "`blz` depends on the moved `app`");
    assert_eq!(key(&a, "util"), key(&b, "util"), "a dependency's key does not hold where a member is");
    std::println!("D96 P3: a moved member is another key");
}

/// D96 P1: a dependency's scope and items records are a function of the dependency, not of the
/// workspace using it. The second workspace has no blaze-edition member (`blz` is Rust 2021
/// there), so it keeps one toolchain crate fewer (`bstd`): every fetched package sits at another
/// tree number. The same crate under the same key must still write byte-equal names and items
/// records (before D96 the items record's file rows held `/<tree>/...`).
/// Prints `D96 P1: <n> crates' records equal in two workspaces`.
#[test]
fn a_dependencys_records_are_equal_in_two_workspaces() {
    let first = made(&IN_ORDER);
    let lock = lock();
    let other = fixture_graph(graph(lock, &IN_ORDER).units.iter().cloned().enumerate().map(|(i, mut unit)| {
        if i == 7 {
            unit.edition = RUST21;
        }
        unit
    }));
    let mut store = store(lock);
    let listed = listed(other, lock, &mut store);
    let second = world(other, lock, listed, &mut store, checkout(), b()).unwrap_or_else(|e| panic!("{e}"));
    assert_ne!(first.toolchain_crates, second.toolchain_crates, "the two workspaces keep the same toolchain crates");

    let (a_inputs, b_inputs) = (first.inputs(g()), second.inputs(g()));
    let a = first.resolve(&a_inputs, &Serial, b()).unwrap_or_else(|e| panic!("{e}"));
    let b = second.resolve(&b_inputs, &Serial, b()).unwrap_or_else(|e| panic!("{e}"));
    let mut equal = 0;
    for name in ["util", "testkit", "std", "proc_macro", "core"] {
        let at = |w: &World<'static>| w.crates.iter().position(|c| c.input.name == name).unwrap_or_else(|| panic!("no crate `{name}`"));
        let (i, j) = (at(&first), at(&second));
        assert_eq!(first.crates[i].input.key, second.crates[j].input.key, "`{name}`: another key");
        let Some(x) = a.try_krate(i) else { panic!("missing `{name}` names in first workspace") };
        let Some(y) = b.try_krate(j) else { panic!("missing `{name}` names in second workspace") };
        let names = |n| blaze_scope::names_record::encode(blaze_own::testing::arena(), n).unwrap_or_else(|e| panic!("`{name}`'s names record: {e:?}"));
        let items = |n| blaze_scope::items_record::encode(n, g()).unwrap_or_else(|e| panic!("`{name}`'s items record: {e:?}"));
        assert!(names(x).as_slice() == names(y).as_slice(), "`{name}`: the names records differ between the two workspaces");
        assert!(
            items(x).as_slice() == items(y).as_slice(),
            "`{name}`: the items records differ between the two workspaces (its files at {:?} and {:?})",
            first.crates[i].input.root,
            second.crates[j].input.root
        );
        equal += 1;
    }
    std::println!("D96 P1: {equal} crates' records equal in two workspaces");
}

/// Target-side `extern crate proc_macro;` on a non-`proc-macro` Rust library (e.g. `proc_macro2`
/// with `feature = "proc-macro"`) resolves through `World::sysroot.proc_macro` and round-trips
/// through `CrateList` (v9 on); without `extern crate proc_macro;`, the same library fails with
/// unresolved `proc_macro` (proving `proc_macro` is NOT leaked into `Externs::prelude`).
#[test]
fn target_lib_extern_crate_proc_macro_resolves_and_negative_control_fails() {
    use crate::crate_list::{CrateGraph as _, CrateList, differences, encode};
    const PM2_LOCK: &str = r#"version = 4

[[package]]
name = "pm2"
version = "0.1.0"
"#;
    let lock = match Lock::read(PM2_LOCK.as_bytes(), g()) {
        Ok(lock) => lock,
        Err(err) => panic!("lock: {err:?}"),
    };
    let lock: &'static Lock<'static> = StdBox::leak(StdBox::new(lock));
    let graph = fixture_graph([unit(lock, "pm2", UnitKind::Lib, false, RUST21, &[], None)]);

    struct OneMember;
    impl Packages<'static> for OneMember {
        fn place(&mut self, _package: LockId) -> Result<Place<'static>, WorldError<'static>> {
            Ok(Place::Checkout { dir: "pm2" })
        }
    }

    let resolve_with = |src: &'static str| {
        let mut places = OneMember;
        let (id, files) = crate::fixture::shelf(TRIPLE, crate::fixture::STD, &[("target_os", Some("macos")), ("unix", None)], g());
        let listed = StdBox::leak(StdBox::new(open_list(&mut Memory(files.into_iter().collect()), id, TRIPLE, graph, lock, &mut places, b()).unwrap_or_else(|e| panic!("{e}"))));
        let mut m = StdMap::new();
        m.insert("pm2/src/lib.rs", src);
        let co: &'static Files = StdBox::leak(StdBox::new(Files(m)));
        let w = world(graph, lock, listed, &mut places, co, b()).unwrap_or_else(|e| panic!("{e}"));
        let Some(pm_id) = w.sysroot.proc_macro else { panic!("Rust target world populates Sysroot::proc_macro") };
        assert_eq!(w.crates[pm_id.index()].input.name, "proc_macro");
        let bytes = encode(&w, &|_| None, g()).unwrap_or_else(|e| panic!("{e}"));
        let cl = CrateList::open(&bytes).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(differences(&w, &cl), 0);
        assert_eq!(cl.sysroot()[3], Some(pm_id.index()));
        let inputs = w.inputs(g());
        let names = w.resolve(&inputs, &Serial, b()).unwrap_or_else(|e| panic!("{e}"));
        let Some(pm2) = w.crate_of_unit[0] else { panic!("pm2") };
        let at = crate::index(pm2);
        let Some(c) = names.try_krate(at) else { panic!("missing pm2 names at {at}") };
        let errors: usize = c.done.values().map(|r| r.scope.errors.len()).sum();
        let bound = names
            .try_lookup(c.root, blaze_surface::Namespace::Types, "TokenStream")
            .unwrap_or_else(|e| panic!("pm2 TokenStream lookup failed: {e:?}"))
            .and_then(|b| names.crate_of(b.def.key));
        (errors, bound, pm_id.index())
    };

    // Positive: explicit `extern crate proc_macro;` resolves `proc_macro::TokenStream` cleanly.
    let (pos_errors, pos_bound, pm_idx) = resolve_with(
        "#![no_std]\nextern crate proc_macro;\npub use proc_macro::TokenStream;\npub fn id(t: proc_macro::TokenStream) -> proc_macro::TokenStream { t }\n",
    );
    assert_eq!(pos_errors, 0, "positive control must resolve with 0 errors");
    assert_eq!(pos_bound, Some(pm_idx), "`TokenStream` must resolve to target `proc_macro`");

    // Negative control: without `extern crate proc_macro;`, `proc_macro` is NOT in scope.
    let (neg_errors, neg_bound, _) = resolve_with(
        "#![no_std]\npub use proc_macro::TokenStream;\npub fn id(t: proc_macro::TokenStream) -> proc_macro::TokenStream { t }\n",
    );
    assert!(neg_errors > 0, "negative control must fail with unresolved `proc_macro`");
    assert_eq!(neg_bound, None, "negative control must NOT bind `TokenStream`");
}

/// A blaze-edition unit's `extern crate proc_macro;` behavior AND its crate key (`implicit_key`)
/// must be 100% independent of whether an unrelated Rust-edition crate is present in the same
/// workspace (no workspace-composition leakage).
#[test]
fn blaze_edition_proc_macro_and_key_are_independent_of_workspace_composition() {
    const MIXED_LOCK: &str = r#"version = 4

[[package]]
name = "blz"
version = "0.1.0"

[[package]]
name = "rust_sib"
version = "0.1.0"
"#;
    let lock = match Lock::read(MIXED_LOCK.as_bytes(), g()) {
        Ok(lock) => lock,
        Err(err) => panic!("lock: {err:?}"),
    };
    let lock: &'static Lock<'static> = StdBox::leak(StdBox::new(lock));
    let Some(blz_pkg) = lock.named("blz").next() else { panic!("blz") };

    struct Placed {
        blz: LockId,
    }
    impl Packages<'static> for Placed {
        fn place(&mut self, package: LockId) -> Result<Place<'static>, WorldError<'static>> {
            if package == self.blz {
                Ok(Place::Checkout { dir: "blz" })
            } else {
                Ok(Place::Checkout { dir: "rust_sib" })
            }
        }
    }

    let run = |with_rust_sibling: bool| {
        let member = unit(lock, "blz", UnitKind::Lib, false, BLAZE, &[], None);
        let sibling = with_rust_sibling.then(|| unit(lock, "rust_sib", UnitKind::Lib, false, RUST21, &[], None));
        let graph = fixture_graph(core::iter::once(member).chain(sibling));
        let mut places = Placed { blz: blz_pkg };
        let (id, files) = crate::fixture::shelf(TRIPLE, crate::fixture::STD, &[("target_os", Some("macos")), ("unix", None)], g());
        let listed = StdBox::leak(StdBox::new(open_list(&mut Memory(files.into_iter().collect()), id, TRIPLE, graph, lock, &mut places, b()).unwrap_or_else(|e| panic!("{e}"))));
        let mut m = StdMap::new();
        m.insert("blz/src/lib.rs", "extern crate proc_macro;\npub use proc_macro::TokenStream;\n");
        m.insert("rust_sib/src/lib.rs", "pub fn ok() {}\n");
        let co: &'static Files = StdBox::leak(StdBox::new(Files(m)));
        let w = world(graph, lock, listed, &mut places, co, b()).unwrap_or_else(|e| panic!("{e}"));
        let Some(blz) = w.crate_of_unit[0] else { panic!("blz") };
        let blz_at = crate::index(blz);
        let blz_key = w.crates[blz_at].input.key;
        let imp_key = crate::implicit_key(&listed.toolchain, w.crates[blz_at].input.implicit).unwrap_or_else(|e| panic!("{e}"));
        let inputs = w.inputs(g());
        let names = w.resolve(&inputs, &Serial, b()).unwrap_or_else(|e| panic!("{e}"));
        let Some(c) = names.try_krate(blz_at) else { panic!("missing blz names at {blz_at}") };
        let bound = names
            .try_lookup(c.root, blaze_surface::Namespace::Types, "TokenStream")
            .unwrap_or_else(|e| panic!("blz TokenStream lookup failed: {e:?}"))
            .and_then(|b| names.crate_of(b.def.key));
        let errors: usize = c.done.values().map(|r| r.scope.errors.len()).sum();
        (w.sysroot.proc_macro.is_some(), blz_key, imp_key, bound, errors)
    };

    let (alone_has_pm, alone_key, alone_imp, alone_bound, alone_errors) = run(false);
    let (mixed_has_pm, mixed_key, mixed_imp, mixed_bound, mixed_errors) = run(true);
    assert!(!alone_has_pm, "pure blaze-edition workspace does not open Rust proc_macro");
    assert!(mixed_has_pm, "mixed workspace opens Rust proc_macro for its Rust sibling");
    assert_eq!(alone_key, mixed_key, "blaze-edition crate key must not move when a Rust sibling joins the workspace");
    assert_eq!(alone_imp, mixed_imp, "blaze-edition implicit_key must not move when a Rust sibling joins the workspace");
    assert_eq!(alone_bound, None, "blaze-edition crate alone cannot resolve `extern crate proc_macro;`");
    assert_eq!(mixed_bound, None, "blaze-edition crate beside a Rust sibling still cannot resolve `extern crate proc_macro;`");
    assert!(alone_errors > 0 && mixed_errors > 0, "both workspaces must refuse `extern crate proc_macro;` in a blaze-edition crate");
}

#[test]
fn a_checkout_placement_must_agree_on_directory_and_membership() {
    use crate::{CheckoutPath, PathKind, checkout_place};
    let id = LockId(3);
    let app = CheckoutPath { id, dir: "app", kind: PathKind::Member };
    assert!(matches!(checkout_place(&[app, app], id, "app", b()), Ok(Place::Checkout { dir: "app" })));
    for other in [CheckoutPath { dir: "moved", ..app }, CheckoutPath { kind: PathKind::External, ..app }] {
        for paths in [[app, other], [other, app]] {
            assert!(matches!(checkout_place(&paths, id, "app", b()), Err(WorldError::PathNotPlaced { package: "app" })));
        }
    }
}

#[test]
fn implicit_identity_includes_entry_and_prelude() {
    let tc = toolchain(crate::Needs { std: false, bstd: true, proc_macro: false, test: false });
    let implicit = blaze_unit_graph::implicit(BLAZE, &UnitKind::Lib);
    let key = |i| match crate::implicit_key(tc, i) {
        Ok(key) => key,
        Err(err) => panic!("bstd: {err:?}"),
    };
    let mut changed = implicit;
    changed.entry = !implicit.entry;
    assert_ne!(key(implicit), key(changed));
    changed = implicit;
    changed.prelude = blaze_unit_graph::Prelude::Blaze(BlazeEdition::Blaze2027);
    assert_ne!(key(implicit), key(changed));

    let mut world = made(&IN_ORDER);
    let mut before = GuardedVec::new_in(g());
    world.write(&mut before);
    let Some(blz) = world.crate_of_unit[7] else { panic!("blz") };
    let blz = crate::index(blz);
    world.crates[blz].input.implicit.entry = true;
    let mut after = GuardedVec::new_in(g());
    world.write(&mut after);
    assert!(before != after);
}

#[test]
fn a_failed_correction_read_preserves_the_pack_refusal() {
    use blaze_fetch::correct::{TABLE, Table};
    use blaze_fetch::pack::{Builder, Kind, Limits};
    let Ok(table) = Table::read(TABLE, blaze_lex::Cpu::BASELINE, g()) else { panic!("correction table") };
    let Some(row) = table.find_text("synstructure", "0.13.1") else { panic!("synstructure correction") };
    let limits = Limits { most_files: 8, most_bytes: 4096, most_path: 128 };
    let mut builder = match Builder::new(Kind::Tree, [7; 32], limits, 0, g()) {
        Ok(value) => value,
        Err(err) => panic!("builder: {err:?}"),
    };
    if let Err(err) = builder.file("src", blaze_fetch::Mode::Submodule, &[1; 20]) {
        panic!("gitlink: {err:?}");
    }
    let bytes = match builder.finish() {
        Ok(bytes) => bytes.to_vec(),
        Err(err) => panic!("pack: {err:?}"),
    };
    let pack = match PackView::open_verified(StdBox::leak(bytes.into_boxed_slice())) {
        Ok(value) => value,
        Err(err) => panic!("verified pack: {err:?}"),
    };
    let unit = StdBox::leak(StdBox::new(unit(lock(), "util", UnitKind::Lib, false, RUST21, &[], None)));
    let bump = b();
    let mut corrected = crate::Scoped::new(Vec::new(), bump.alloc());
    let mut used = GuardedVec::new_in(g());
    let result = crate::correct_pack(row, pack, 1, "", unit, &mut corrected, &mut used, bump);
    let Err(error) = result else { panic!("refused read") };
    assert!(matches!(error, WorldError::Correction { why, .. } if why.contains("src/lib.rs") && why.contains("Submodule")));
    assert!(corrected.is_empty() && used.is_empty());
}

#[test]
fn refusal_lookup_distinguishes_gaps_and_endpoints() {
    use blaze_scope::units::{RefusedCrate, UnitsError};
    let mut world = made(&IN_ORDER);
    for krate in [1, 3, 5] {
        world.refused.push(RefusedCrate { krate, why: UnitsError::NoMacroToolchain { krate: "derive", target: "wasm32-wasip1" } });
    }
    for krate in 0..7 {
        assert_eq!(world.refusal(krate).is_some(), krate % 2 == 1);
    }
}
