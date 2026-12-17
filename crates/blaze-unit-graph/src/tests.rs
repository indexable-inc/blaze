//! The rules on small fixtures, the diamond, resolver 1 against 2 on a build-dependency,
//! target-specific and dev-dependency cases, the planted bugs, and two properties on drawn
//! workspaces: enabling a feature removes nothing, and the order the work is taken in changes
//! nothing.

mod order;
mod source;

use core::fmt;

use blaze_manifest::layout::{DepKind, ExtraKind};
use blaze_manifest::lock::{Lock, LockId};
use blaze_own::cap::String as CapString;
use blaze_own::{Alloc, DropWith, String, replace_linear};
use blaze_sim::{Broke, Config, Tape};
use edition::{Edition, PackageEdition};

use crate::input::{Ask, Bin, CfgAtom, Dep, DepSource, FeatureDef, FeatureValue, HostFeatureSide, HostUnitAsk, HostUnitKind, Lib, Package, Platform, Resolver, TargetDesc};
use crate::{Extra, LeftOutKind, Pass, Plant, Resolution, UnitError, UnitGraph, UnitId, UnitKind, record, scratch};

/// The tests' allocator: the test heap (`blaze_own::testing`), never `Global`.
fn a() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

#[test]
fn retaining_graph_entries_preserves_order_and_releases_removed_entries() {
    let counting = blaze_own::testing::Counting::new(a());
    let erased = blaze_own::Erased::new(&counting);
    let alloc = erased.handle();
    let mut entries = scratch::<blaze_own::Box<u32, Alloc<'_>>>(alloc);
    for value in [2, 1, 4, 3] {
        entries.push(blaze_own::Box::new_in(value, alloc));
    }
    let before = counting.live();
    entries.retain(|entry| **entry % 2 == 1);
    assert_eq!(entries.len(), 2);
    assert_eq!(*entries[0], 1);
    assert_eq!(*entries[1], 3);
    assert_eq!(counting.live() + 2, before);
    drop(entries);
    counting.assert_empty();
}

/// Text in the test heap.
type Txt = crate::Text<'static>;

struct Buffer(CapString);

fn buffer() -> Buffer {
    Buffer(CapString::new())
}

impl Drop for Buffer {
    fn drop(&mut self) {
        replace_linear(&mut self.0, CapString::new()).drop_with(a());
    }
}

impl core::ops::Deref for Buffer {
    type Target = CapString;

    fn deref(&self) -> &CapString {
        &self.0
    }
}

impl core::ops::DerefMut for Buffer {
    fn deref_mut(&mut self) -> &mut CapString {
        &mut self.0
    }
}

/// Test collections keep their cleanup guard across returns and failed assertions.
type Vs<T> = crate::Scratch<'static, T>;

impl<T> FromIterator<T> for crate::Scratch<'static, T> {
    fn from_iter<I: IntoIterator<Item = T>>(items: I) -> Self {
        with alloc = a() { crate::Scratch::from_iter(items) }
    }
}

fn fixture<T, const N: usize>(items: [T; N]) -> Vs<T> {
    items.into_iter().collect()
}

fn t(s: &str) -> Txt {
    String::from_str_in(s, a())
}

/// A value's text (its `Display`) in the test heap: a `&str` copied, a version or a note shown.
trait Own {
    fn own(&self) -> Txt;
}

impl<T: fmt::Display + ?Sized> Own for T {
    fn own(&self) -> Txt {
        crate::format_cap(a(), format_args!("{}", self))
    }
}

/// `parts` joined by `sep`, in the test heap.
fn join<S: AsRef<str>>(parts: &[S], sep: &str) -> Buffer {
    let mut out = buffer();
    for (at, part) in parts.iter().enumerate() {
        if at > 0 {
            with alloc = a() { out.push_str(sep); }
        }
        with alloc = a() { out.push_str(part.as_ref()); }
    }
    out
}

/// An oracle's finding, written in the test heap and handed to blaze-sim's `Broke`, which copies
/// it into its own `String` (blaze-sim's test API still holds the global heap's; no `std` path is
/// named here, so the tests are ready for the blaze edition once its tests are built: S5b).
fn oracle(why: fmt::Arguments<'_>) -> Broke {
    Broke::oracle(crate::format_cap(a(), why).as_str())
}

/// The harness gone wrong (see [`oracle`]): `Broke::Harness` has no constructor from text, so the
/// text is converted by `From<&str>` into the variant's own `String`.
fn harness(why: fmt::Arguments<'_>) -> Broke {
    Broke::Harness(crate::format_cap(a(), why).as_str().into())
}

/// tempo-primitives and reth-codecs in miniature: dev-dependency unification (src/tests/dev_unify.rs).
mod dev_unify;

/// A dependency entry of a fixture.
#[derive(Clone)]
struct D {
    key: Txt,
    package: Txt,
    kind: DepKind,
    platform: Option<Txt>,
    optional: bool,
    default_features: bool,
    features: Vs<Txt>,
    /// A version requirement, which also picks among two locked versions.
    req: Option<Txt>,
}

fn dep(key: &str) -> D {
    D {
        key: key.own(),
        package: key.own(),
        kind: DepKind::Normal,
        platform: None,
        optional: false,
        default_features: true,
        features: scratch(a()),
        req: None,
    }
}

impl D {
    fn optional(mut self) -> D {
        self.optional = true;
        self
    }
    fn no_default(mut self) -> D {
        self.default_features = false;
        self
    }
    fn features(mut self, fs: &[&str]) -> D {
        self.features = fs.iter().map(|f| (*f).own()).collect();
        self
    }
    fn build(mut self) -> D {
        self.kind = DepKind::Build;
        self
    }
    fn dev(mut self) -> D {
        self.kind = DepKind::Dev;
        self
    }
    fn on(mut self, platform: &str) -> D {
        self.platform = Some(platform.own());
        self
    }
    fn package(mut self, package: &str) -> D {
        self.package = package.own();
        self
    }
    fn req(mut self, req: &str) -> D {
        self.req = Some(req.own());
        self
    }
}

/// A package of a fixture.
#[derive(Clone)]
struct P {
    name: Txt,
    version: Txt,
    member: bool,
    lib: bool,
    proc_macro: bool,
    /// Each binary's name and its `required-features`.
    bins: Vs<(Txt, Vs<Txt>)>,
    /// Each integration test, example or bench: its kind, name and `required-features`.
    extras: Vs<(ExtraKind, Txt, Vs<Txt>)>,
    build: bool,
    edition: Edition,
    features: Vs<(Txt, Vs<Txt>)>,
    deps: Vs<D>,
    /// Its manifest is not on disk.
    missing: bool,
}

fn pkg(name: &str) -> P {
    P {
        name: name.own(),
        version: "1.0.0".own(),
        member: false,
        lib: true,
        proc_macro: false,
        bins: scratch(a()),
        extras: scratch(a()),
        build: false,
        edition: Edition::Edition2021,
        features: scratch(a()),
        deps: scratch(a()),
        missing: false,
    }
}

impl P {
    fn member(mut self) -> P {
        self.member = true;
        self
    }
    fn version(mut self, v: &str) -> P {
        self.version = v.own();
        self
    }
    fn proc_macro(mut self) -> P {
        self.proc_macro = true;
        self
    }
    fn bin(mut self, name: &str) -> P {
        self.bins.push((name.own(), scratch(a())));
        self
    }
    /// A binary with `required-features = [..]`.
    fn bin_requiring(mut self, name: &str, required: &[&str]) -> P {
        self.bins.push((name.own(), required.iter().map(|f| (*f).own()).collect()));
        self
    }
    /// An integration test, example or bench with `required-features = [..]`.
    fn extra_requiring(mut self, kind: ExtraKind, name: &str, required: &[&str]) -> P {
        self.extras.push((kind, name.own(), required.iter().map(|f| (*f).own()).collect()));
        self
    }
    fn build(mut self) -> P {
        self.build = true;
        self
    }
    fn missing(mut self) -> P {
        self.missing = true;
        self
    }
    fn feature(mut self, name: &str, values: &[&str]) -> P {
        self.features.push((name.own(), values.iter().map(|v| (*v).own()).collect()));
        self
    }
    fn dep(mut self, d: D) -> P {
        self.deps.push(d);
        self
    }

    /// The facts, with the implicit features of optional dependencies as the layout makes them:
    /// one per optional dependency no feature names as `dep:x`, in every edition.
    fn facts(&self) -> Package<'static> {
        let mut features = scratch(a());
        for (name, values) in self.features.iter() {
            let mut vs = scratch(a());
            for v in values.iter() {
                vs.push(FeatureValue::parse(v, a()));
            }
            features.push(FeatureDef { name: t(name), values: vs });
        }
        for d in self.deps.iter().filter(|d| d.optional) {
            let named = self.features.iter().any(|(_, vs)| {
                vs.iter().any(|v| v.strip_prefix("dep:") == Some(d.key.as_str()))
            });
            let exists = features.iter().any(|f: &FeatureDef<'_>| f.name.as_str() == d.key);
            if !named && !exists {
                let mut vs = scratch(a());
                vs.push(FeatureValue::Dep(t(&d.key)));
                features.push(FeatureDef { name: t(&d.key), values: vs });
            }
        }
        // Unstable (core's sort; std's stable one is not in a no_std test): feature names are unique.
        features.as_mut_slice().sort_unstable_by(|x, y| x.name.as_str().cmp(y.name.as_str()));
        let mut deps = scratch(a());
        for d in self.deps.iter() {
            let mut fs = scratch(a());
            for f in d.features.iter() {
                fs.push(t(f));
            }
            deps.push(Dep {
                key: t(&d.key),
                package: t(&d.package),
                kind: d.kind,
                platform: d.platform.as_ref().map(|p| Platform::parse(p, a())),
                optional: d.optional,
                default_features: d.default_features,
                features: fs,
                source: DepSource::Registry { req: d.req.as_ref().map(|r| t(r)) },
                artifact: None,
            });
        }
        let mut bins = scratch(a());
        for (b, required) in self.bins.iter() {
            let mut required_features = scratch(a());
            for f in required.iter() {
                required_features.push(t(f));
            }
            let root = crate::format_cap(a(), format_args!("src/bin/{b}.rs"));
            bins.push(Bin { name: t(b), root, required_features });
        }
        let mut extras = scratch(a());
        for (kind, name, required) in self.extras.iter() {
            let mut required_features = scratch(a());
            for f in required.iter() {
                required_features.push(t(f));
            }
            required_features.as_mut_slice().sort_unstable_by(|x: &String<Alloc<'static>>, y: &String<Alloc<'static>>| x.as_str().cmp(y.as_str()));
            let dir = match kind {
                ExtraKind::Test => "tests",
                ExtraKind::Example => "examples",
                ExtraKind::Bench => "benches",
            };
            let root = crate::format_cap(a(), format_args!("{dir}/{name}.rs"));
            extras.push(Extra { kind: *kind, name: t(name), root, harness: true, test: *kind == ExtraKind::Test, required_features });
        }
        Package {
            name: t(&self.name),
            edition: PackageEdition { syntax: self.edition, blaze: None },
            lib: self.lib.then(|| Lib { crate_name: {
                    let mut name = String::new_in(a());
                    name.extend(self.name.chars().map(|c| if c == '-' { '_' } else { c }));
                    name
                }, root: t("src/lib.rs"), proc_macro: self.proc_macro }),
            bins,
            extras,
            build: self.build.then(|| t("build.rs")),
            links: None,
            features,
            deps,
            meta: crate::PackageMeta::unstated(a()),
            patched_from: scratch(a()),
        }
    }
}

/// The lock of a world: one package per fixture package, every entry naming the one its
/// requirement fits.
fn lock_text(world: &[P]) -> Buffer {
    let mut out = buffer();
    with alloc = a() { out.push_str("version = 4\n"); }
    // Fixtures use literal version prefixes and the first matching world element.
    let mut prefixes = blaze_own::BTreeMap::new_in(a());
    let mut counts = blaze_own::BTreeMap::new_in(a());
    for q in world {
        *counts.entry(q.name.as_str()).or_insert(0usize) += 1;
        for (end, _) in q.version.char_indices() {
            prefixes.entry((q.name.as_str(), &q.version[..end])).or_insert(q);
        }
        prefixes.entry((q.name.as_str(), q.version.as_str())).or_insert(q);
    }
    for p in world {
        with alloc = a() { out.push_str(&crate::format_cap(a(), format_args!("\n[[package]]\nname = \"{}\"\nversion = \"{}\"\n", p.name, p.version))); }
        if !p.member {
            with alloc = a() { out.push_str("source = \"registry+https://github.com/rust-lang/crates.io-index\"\n"); }
            with alloc = a() { out.push_str("checksum = \"0000000000000000000000000000000000000000000000000000000000000000\"\n"); }
        }
        let mut entries: Vs<Txt> = scratch(a());
        for d in p.deps.iter() {
            if d.kind == DepKind::Dev && !p.member {
                continue;
            }
            let key = (d.package.as_str(), d.req.as_deref().unwrap_or(""));
            let Some(&q) = prefixes.get(&key) else { continue };
            let entry = if counts.get(q.name.as_str()) == Some(&1) {
                q.name.clone()
            } else {
                crate::format_cap(a(), format_args!("{} {}", q.name, q.version))
            };
            entries.push(entry);
        }
        entries.as_mut_slice().sort_unstable();
        entries.dedup();
        if !entries.is_empty() {
            with alloc = a() { out.push_str("dependencies = [\n"); }
            for e in entries.iter() {
                with alloc = a() { out.push_str(&crate::format_cap(a(), format_args!(" \"{e}\",\n"))); }
            }
            with alloc = a() { out.push_str("]\n"); }
        }
    }
    out
}

fn fixture_lock(world: &[P]) -> Result<Lock<'static>, Txt> {
    let out = lock_text(world);
    Lock::read(out.as_bytes(), a())
        .map_err(|error| crate::format_cap(a(), format_args!("{error}\n{}", out.as_str())))
}

fn mac() -> TargetDesc<'static> {
    TargetDesc::new("aarch64-apple-darwin", [CfgAtom::flag("unix", a()), CfgAtom::pair("target_os", "macos", a()), CfgAtom::pair("target_arch", "aarch64", a())], a())
}

fn windows() -> TargetDesc<'static> {
    TargetDesc::new("x86_64-pc-windows-msvc", [CfgAtom::flag("windows", a()), CfgAtom::pair("target_os", "windows", a()), CfgAtom::pair("target_arch", "x86_64", a())], a())
}

/// How a fixture is solved.
#[derive(Clone)]
struct Opts {
    resolver: Resolver,
    features: Vs<Txt>,
    all_features: bool,
    no_default_features: bool,
    tests: bool,
    target: TargetDesc<'static>,
    plant: Plant,
}

fn opts(resolver: Resolver) -> Opts {
    Opts { resolver, features: scratch(a()), all_features: false, no_default_features: false, tests: false, target: mac(), plant: Plant::None }
}

fn solve_by(world: &[P], o: &Opts, pick: &mut dyn FnMut(usize) -> usize) -> Result<UnitGraph<'static>, UnitError<'static>> {
    match settle_by(world, o, pick)? {
        Pass::Done(graph) => Ok(graph),
        Pass::Partial(partial) => panic!("the fixture's manifests of {:?} are missing: no graph", partial.missing()),
        Pass::Need(needs) => panic!("settle_by ended on a need of {needs:?}"),
    }
}

/// The world resolved to its end: `Done` or `Partial`, never `Need`.
fn settle_by(world: &[P], o: &Opts, pick: &mut dyn FnMut(usize) -> usize) -> Result<Pass<'static>, UnitError<'static>> {
    let lock = crate::must_ok(fixture_lock(world), "fixture lock");
    // fixture_lock emits one table per world element in order, which Lock::read preserves.
    let members = || world.iter().enumerate().filter(|(_, p)| p.member).map(|(i, p)| (LockId(crate::low_u32(i)), p));
    let mut roots = scratch(a());
    for (id, _) in members() {
        roots.push(id);
    }
    let mut features = scratch(a());
    for f in o.features.iter() {
        features.push(t(f));
    }
    let ask = Ask { roots, features, all_features: o.all_features, no_default_features: o.no_default_features, tests: o.tests };
    let host = mac();
    let mut res = Resolution::new(&lock, &o.target, &host, &ask, o.resolver, a());
    res.plant(o.plant);
    for (id, p) in members() {
        res.member(id, p.facts())?;
    }
    for _ in 0..64 {
        match res.run(pick)? {
            Pass::Need(needs) => {
                for id in needs.iter() {
                    let p = &world[id.index()];
                    res.package(*id, (!p.missing).then(|| p.facts()))?;
                }
            }
            settled => return Ok(settled),
        }
    }
    panic!("no fixpoint in 64 passes");
}

fn solve(world: &[P], o: &Opts) -> Result<UnitGraph<'static>, UnitError<'static>> {
    solve_by(world, o, &mut |n| n - 1)
}

/// Each unit as one line: `name version kind side [features] -> deps`.
fn lines(graph: &UnitGraph<'_>) -> Vs<Txt> {
    graph
        .units
        .iter()
        .map(|u| {
            let kind = match &u.kind {
                UnitKind::Lib => "lib".own(),
                UnitKind::ProcMacro => "proc-macro".own(),
                UnitKind::Bin(b) => crate::format_cap(a(), format_args!("bin:{b}")),
                UnitKind::BuildScript => "build".own(),
                UnitKind::Test { bin: None } => "test".own(),
                UnitKind::Test { bin: Some(b) } => crate::format_cap(a(), format_args!("test:{b}")),
                UnitKind::IntegrationTest(x) => crate::format_cap(a(), format_args!("integration-test:{}", x.name)),
                UnitKind::Example(x) => crate::format_cap(a(), format_args!("example:{}", x.name)),
                UnitKind::Bench(x) => crate::format_cap(a(), format_args!("bench:{}", x.name)),
            };
            let side = if u.for_host { "host" } else { "target" };
            let fs: Vs<&str> = u.features.iter().map(|f| f.as_str()).collect();
            let ds: Vs<Txt> = u.deps.iter().map(|d| crate::format_cap(a(), format_args!("{}={}", d.name, graph.units[d.unit.index()].name))).collect();
            let features = join(fs.as_slice(), ",");
            let deps = join(ds.as_slice(), ",");
            crate::format_cap(a(), format_args!("{} {} {kind} {side} [{}] -> {}", u.name, u.version, features.as_str(), deps.as_str()))
        })
        .collect()
}

fn ok(world: &[P], o: &Opts) -> Vs<Txt> {
    match solve(world, o) {
        Ok(graph) => lines(&graph),
        Err(e) => panic!("{e}"),
    }
}

fn features_of(lines: &Vs<Txt>, prefix: &str) -> Vs<Txt> {
    lines.iter().filter(|l| l.starts_with(prefix)).cloned().collect()
}

/// Rule 1: `x/f` turns on optional `x`, its feature `f`, and the implicit feature `x`.
#[test]
fn slash_turns_on_the_dependency_and_its_implicit_feature() {
    let world = [
        pkg("app").member().feature("default", &["fast"]).feature("fast", &["x/simd"]).dep(dep("x").optional()),
        pkg("x").feature("simd", &[]),
    ];
    let got = ok(&world, &opts(Resolver::V2));
    assert_eq!(
        got,
        fixture([
            "app 1.0.0 lib target [default,fast,x] -> x=x".own(),
            "x 1.0.0 lib target [simd] -> ".own(),
        ])
    );
}

#[test]
fn batched_root_requests_match_plain_qualified_and_weak_names() {
    let world = [
        pkg("app").member().feature("shared", &[]).dep(dep("x").optional()),
        pkg("other").member().feature("shared", &[]).feature("only", &[]),
        pkg("x").feature("simd", &[]),
    ];
    let options = Opts {
        features: fixture(["shared".own(), "other/only".own(), "x?/simd".own(), "x".own(), "shared".own()]),
        ..opts(Resolver::V2)
    };
    let got = ok(&world, &options);
    assert_eq!(features_of(&got, "app "), fixture(["app 1.0.0 lib target [shared,x] -> x=x".own()]));
    assert_eq!(features_of(&got, "other "), fixture(["other 1.0.0 lib target [only,shared] -> ".own()]));
    assert_eq!(features_of(&got, "x "), fixture(["x 1.0.0 lib target [simd] -> ".own()]));
}

#[test]
fn nested_slashes_do_not_walk_transitive_dependencies() {
    let world = [
        pkg("app").member().feature("default", &["x/y/simd"]).dep(dep("x")),
        pkg("x").dep(dep("y")),
        pkg("y").feature("simd", &[]),
    ];
    match solve(&world, &opts(Resolver::V2)) {
        Err(UnitError::NoSuchFeature { package, feature, .. }) => {
            assert_eq!((package.as_str(), feature.as_str()), ("x", "y/simd"));
        }
        Err(e) => panic!("{e}"),
        Ok(g) => panic!("nested request reached y: {:?}", lines(&g)),
    }
}

#[test]
fn cyclic_defaults_unify_duplicate_weak_and_strong_requests_in_either_order() {
    let world = [
        pkg("app").member()
            .feature("default", &["loop", "x?/simd", "x?/simd"])
            .feature("loop", &["default", "x/simd", "x/simd"])
            .dep(dep("x").optional()),
        pkg("x").feature("default", &["simd"]).feature("simd", &["default"]),
    ];
    let options = opts(Resolver::V2);
    let expected = fixture([
        "app 1.0.0 lib target [default,loop,x] -> x=x".own(),
        "x 1.0.0 lib target [default,simd] -> ".own(),
    ]);
    assert_eq!(ok(&world, &options), expected);
    match solve_by(&world, &options, &mut |_| 0) {
        Ok(g) => assert_eq!(lines(&g), expected),
        Err(e) => panic!("{e}"),
    }
}

/// Rule 1 and 2: `dep:x` turns `x` on with no feature `x`; asking for `x` is an error; the
/// planted bug (an implicit feature made anyway) is caught.
#[test]
fn dep_colon_makes_no_implicit_feature() {
    let world = [
        pkg("app").member().dep(dep("lib").features(&["x"])),
        pkg("lib").feature("tls", &["dep:x"]).dep(dep("x").optional()),
        pkg("x"),
    ];
    match solve(&world, &opts(Resolver::V2)) {
        Err(UnitError::NoSuchFeature { package, feature, .. }) => assert_eq!((package.as_str(), feature.as_str()), ("lib", "x")),
        Err(e) => panic!("another error: {e}"),
        Ok(g) => panic!("`x` was a feature of `lib`: {:?}", lines(&g)),
    }
    let planted = Opts { plant: Plant::DepMakesImplicit, ..opts(Resolver::V2) };
    assert!(solve(&world, &planted).is_ok(), "the planted bug went unseen");
    let on = [
        pkg("app").member().dep(dep("lib").features(&["tls"])),
        pkg("lib").feature("tls", &["dep:x"]).dep(dep("x").optional()),
        pkg("x"),
    ];
    assert_eq!(features_of(&ok(&on, &opts(Resolver::V2)), "lib "), fixture(["lib 1.0.0 lib target [tls] -> x=x".own()]));
}

/// A binary whose `required-features` are not all on is no unit (the Cargo Book, "Cargo
/// Targets", "The `required-features` field": "If any of the required features are not
/// enabled, the target will be skipped"). tempo's bin/tempo in miniature: `tempo-localnet`
/// requires `localnet = ["dep:nix"]`, nix a `cfg(unix)` optional dependency; made with default
/// features it was checked without `nix`: three false "cannot find `nix`". Controls: with the
/// feature on, the binary is a unit and has `nix`; a required name the package lacks is the
/// package's error, never a skip; `dep/feature` holds only when the dependency has it.
#[test]
fn required_features_skip_a_binary() {
    let world = |required: &'static [&'static str]| {
        [
            pkg("app")
                .member()
                .bin("app")
                .bin_requiring("app-localnet", required)
                .feature("localnet", &["dep:nix"])
                .dep(dep("nix").optional().on("cfg(unix)")),
            pkg("nix").feature("signal", &[]),
        ]
    };
    let bins = |o: &Opts, required: &'static [&'static str]| -> Vs<Txt> {
        ok(&world(required), o).iter().filter(|l| l.contains(" bin:")).cloned().collect()
    };
    let off = opts(Resolver::V2);
    assert_eq!(bins(&off, &["localnet"]), fixture(["app 1.0.0 bin:app target [] -> app=app".own()]));
    let on = Opts { features: fixture(["localnet".own()]), ..opts(Resolver::V2) };
    assert_eq!(
        bins(&on, &["localnet"]),
        fixture([
            "app 1.0.0 bin:app target [localnet] -> app=app,nix=nix".own(),
            "app 1.0.0 bin:app-localnet target [localnet] -> app=app,nix=nix".own(),
        ])
    );
    let all = Opts { all_features: true, ..opts(Resolver::V2) };
    assert_eq!(bins(&all, &["localnet"]).len(), 2, "--all-features turns the required feature on");
    match solve(&world(&["no-such"]), &off) {
        Err(UnitError::NoSuchFeature { package, feature, .. }) => assert_eq!((package.as_str(), feature.as_str()), ("app", "no-such")),
        Err(e) => panic!("another error: {e}"),
        Ok(g) => panic!("an unknown required feature was skipped quietly: {:?}", lines(&g)),
    }
    // `nix/signal`: nix on (by `localnet`) but without `signal` skips; with it, a unit.
    assert_eq!(bins(&on, &["nix/signal"]).len(), 1, "nix lacks `signal`: the binary is skipped");
    let signal = Opts { features: fixture(["localnet".own(), "nix/signal".own()]), ..opts(Resolver::V2) };
    assert_eq!(bins(&signal, &["nix/signal"]).len(), 2, "nix has `signal`: the binary is a unit");
}

/// An integration test, example or bench whose `required-features` are not all on is no unit
/// and is said (the Cargo Book, "Cargo Targets", "The `required-features` field": "If any of
/// the required features are not enabled, the target will be skipped."). turso in miniature
/// (c1814): `core`'s bench `logical_log_serialization` requires `bench`, bindings/rust's
/// example `sync_example` requires `sync`; both were checked without them. TWIN: with
/// `--features bench,sync` both are units and nothing is left out. CONTROL: a target with no
/// `required-features` beside them is a unit either way, and the binary rule says its own
/// skip too. The record holds the left-out list: decode gives it back equal.
#[test]
fn required_features_skip_a_test_example_or_bench_and_say_so() {
    let world = [pkg("turso")
        .member()
        .feature("bench", &[])
        .feature("sync", &[])
        .bin_requiring("turso-sync", &["sync"])
        .extra_requiring(ExtraKind::Bench, "logical_log_serialization", &["bench"])
        .extra_requiring(ExtraKind::Example, "sync_example", &["sync"])
        .extra_requiring(ExtraKind::Example, "both", &["sync", "bench"])
        .extra_requiring(ExtraKind::Test, "plain", &[])];
    let tests = Opts { tests: true, ..opts(Resolver::V2) };
    let graph = crate::must_ok(solve(&world, &tests), "resolve workspace");
    let extras: Vs<Txt> = lines(&graph).iter().filter(|l| l.contains("integration-test:") || l.contains("example:") || l.contains("bench:")).cloned().collect();
    assert_eq!(extras, fixture(["turso 1.0.0 integration-test:plain target [] -> turso=turso".own()]), "only the target with nothing required");
    let said: Vs<(LeftOutKind, &str, Vs<&str>)> =
        graph.left_out.iter().map(|l| (l.kind, l.name.as_str(), l.off.iter().map(|f| f.as_str()).collect())).collect();
    assert_eq!(
        said,
        fixture([
            (LeftOutKind::Bin, "turso-sync", fixture(["sync"])),
            (LeftOutKind::Example, "both", fixture(["bench", "sync"])),
            (LeftOutKind::Example, "sync_example", fixture(["sync"])),
            (LeftOutKind::Bench, "logical_log_serialization", fixture(["bench"])),
        ]),
        "each skip is said, with what is off"
    );
    let note = graph.left_out[3].own();
    assert!(note.contains("bench target `logical_log_serialization` of package `turso`") && note.contains("`bench` is not enabled"), "{note}");
    let two = graph.left_out[1].own();
    assert!(two.contains("required features `bench`, `sync` are not enabled"), "{two}");
    let bytes = crate::must_ok(record::encode(&graph, &tests.target, &mac(), a()), "its own cfg");
    let back = crate::must_ok(record::decode(bytes.as_slice(), a()), "the record decodes");
    assert_eq!(back.graph.left_out, graph.left_out, "the record holds the left-out targets");

    let on = Opts { features: fixture(["bench".own(), "sync".own()]), ..tests.clone() };
    let graph = crate::must_ok(solve(&world, &on), "resolve workspace");
    let made: Vs<Txt> = lines(&graph).iter().filter(|l| l.contains("example:") || l.contains("bench:") || l.contains(" bin:")).cloned().collect();
    assert_eq!(made.len(), 4, "TWIN: with the features on every target is a unit: {made:?}");
    assert!(graph.left_out.is_empty(), "TWIN: nothing is left out: {:?}", graph.left_out);
    // A required name the package lacks is the package's error, never a skip.
    let wrong = [pkg("turso").member().extra_requiring(ExtraKind::Bench, "b", &["no-such"])];
    match solve(&wrong, &tests) {
        Err(UnitError::NoSuchFeature { feature, asked_by, .. }) => assert_eq!((feature.as_str(), asked_by.as_str()), ("no-such", "the required-features of bench b")),
        Err(e) => panic!("another error: {e}"),
        Ok(g) => panic!("an unknown required feature was skipped quietly: {:?}", lines(&g)),
    }
}

/// Rule 1: `x?/f` does not turn `x` on; when `x` is on for another reason, `f` follows.
#[test]
fn weak_feature_waits_for_its_dependency() {
    let off = [
        pkg("app").member().feature("default", &["x?/simd"]).dep(dep("x").optional()),
        pkg("x").feature("simd", &[]),
    ];
    assert_eq!(ok(&off, &opts(Resolver::V2)), fixture(["app 1.0.0 lib target [default] -> ".own()]));
    let planted = Opts { plant: Plant::WeakEnables, ..opts(Resolver::V2) };
    let got = match solve(&off, &planted) {
        Ok(g) => lines(&g),
        Err(e) => panic!("{e}"),
    };
    assert_ne!(got, fixture(["app 1.0.0 lib target [default] -> ".own()]), "the planted bug went unseen");
    // On: the weak value comes before or after the dependency is turned on.
    for order in [["x?/simd", "x"], ["x", "x?/simd"]] {
        let on = [pkg("app").member().feature("default", &order).dep(dep("x").optional()), pkg("x").feature("simd", &[])];
        assert_eq!(features_of(&ok(&on, &opts(Resolver::V2)), "x "), fixture(["x 1.0.0 lib target [simd] -> ".own()]));
    }
}

/// Rule 2 through the real reader: an edition-2024 manifest's optional dependency makes an
/// implicit feature, and one named by `dep:` does not.
#[test]
fn implicit_features_in_every_edition() {
    let text = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\nx = { version = \"1\", optional = true }\ny = { version = \"1\", optional = true }\n\n[features]\ntls = [\"dep:y\"]\n";
    let mut reader = match blaze_manifest::layout::Layout::new("", a()) {
        Ok(r) => r,
        Err(e) => panic!("{e}"),
    };
    let units = loop {
        match reader.pass() {
            Ok(blaze_manifest::layout::Pass::Done(units)) => break units,
            Ok(blaze_manifest::layout::Pass::Need(needs)) => {
                for need in needs.iter() {
                    match need {
                        blaze_manifest::layout::Need::Manifest(path) => {
                            let answer = (path.as_str() == "Cargo.toml").then_some(text);
                            if let Err(e) = reader.manifest(path, answer) {
                                panic!("{e}");
                            }
                        }
                        blaze_manifest::layout::Need::Listing(dir) => {
                            let src = [blaze_manifest::layout::Entry { name: "lib.rs", is_dir: false }];
                            let top = [blaze_manifest::layout::Entry { name: "src", is_dir: true }];
                            let listed: &[blaze_manifest::layout::Entry<'_>] = if dir.as_str() == "src" { &src } else { &top };
                            reader.listing(dir, Some(listed));
                        }
                    }
                }
            }
            Err(e) => panic!("{e}"),
        }
    };
    let p = Package::from_member(&units.members[0], a());
    assert_eq!(p.edition.syntax, Edition::Edition2024);
    assert!(p.feature("x").is_some(), "no implicit feature `x` in edition 2024");
    assert!(p.feature("y").is_none(), "`dep:y` left an implicit feature `y`");
}

/// Integration tests, examples and benches are units (test.md, "The other targets": "each file
/// its own unit, kind test, depending on the library's PLAIN unit and the dev-dependencies"),
/// through the real reader with `with_test_targets`: a package with `src/lib.rs`, `tests/a.rs`,
/// `tests/b/main.rs`, `examples/e.rs`, `benches/x.rs` and `[[test]] name = "c" path =
/// "other/c.rs" harness = false`. For `test` (`Ask::tests`) the graph holds one unit per target,
/// each depending on the plain library unit (and the dev-dependency `rand`); for `run`/`build`
/// it holds none of them. Prints:
///
/// ```text
/// test: pkg 1.0.0 lib target [] ->  | pkg 1.0.0 test target [] -> rand=rand | pkg 1.0.0 integration-test:a target [] -> pkg=pkg,rand=rand | pkg 1.0.0 integration-test:b target [] -> pkg=pkg,rand=rand | pkg 1.0.0 integration-test:c target [] -> pkg=pkg,rand=rand | pkg 1.0.0 example:e target [] -> pkg=pkg,rand=rand | pkg 1.0.0 bench:x target [] -> pkg=pkg,rand=rand
/// run: pkg 1.0.0 lib target [] ->
/// ```
///
/// (`rand`'s own units sort before `pkg`'s and are left out of the lines.)
#[test]
fn integration_tests_examples_and_benches_are_units() {
    let manifest = "[package]\nname = \"pkg\"\nversion = \"1.0.0\"\nedition = \"2021\"\n\n[dev-dependencies]\nrand = \"1\"\n\n[[test]]\nname = \"c\"\npath = \"other/c.rs\"\nharness = false\n";
    let files: [&'static str; 6] = ["src/lib.rs", "tests/a.rs", "tests/b/main.rs", "examples/e.rs", "benches/x.rs", "other/c.rs"];
    let mut reader = match blaze_manifest::layout::Layout::new("", a()) {
        Ok(r) => r.with_test_targets(),
        Err(e) => panic!("{e}"),
    };
    let units = loop {
        match reader.pass() {
            Ok(blaze_manifest::layout::Pass::Done(units)) => break units,
            Ok(blaze_manifest::layout::Pass::Need(needs)) => {
                for need in needs.iter() {
                    match need {
                        blaze_manifest::layout::Need::Manifest(path) => {
                            let answer = (path.as_str() == "Cargo.toml").then_some(manifest);
                            if let Err(e) = reader.manifest(path, answer) {
                                panic!("{e}");
                            }
                        }
                        blaze_manifest::layout::Need::Listing(dir) => {
                            // Every first component under `dir`, from the file list.
                            let mut listed: Vs<blaze_manifest::layout::Entry<'static>> = scratch(a());
                            for path in files {
                                let rest = match dir.is_empty() {
                                    true => Some(path),
                                    false => path.strip_prefix(dir.as_str()).and_then(|rest| rest.strip_prefix('/')),
                                };
                                let Some(rest) = rest else { continue };
                                let (name, is_dir) = match rest.find('/') {
                                    Some(cut) => (&rest[..cut], true),
                                    None => (rest, false),
                                };
                                if !listed.iter().any(|entry| entry.name == name) {
                                    listed.push(blaze_manifest::layout::Entry { name, is_dir });
                                }
                            }
                            reader.listing(dir, (!listed.is_empty()).then_some(listed.as_slice()));
                        }
                    }
                }
            }
            Err(e) => panic!("{e}"),
        }
    };
    let facts = Package::from_member(&units.members[0], a());
    let world = [pkg("pkg").member().dep(dep("rand").dev()), pkg("rand")];
    let lock = crate::must_ok(fixture_lock(&world), "fixture lock");
    let root = crate::must_some(lock.named("pkg").next(), "pkg is locked");
    let rand = crate::must_some(lock.named("rand").next(), "rand is locked");
    let graph_for = |tests: bool| -> Buffer {
        let mut roots = scratch(a());
        roots.push(root);
        let ask = Ask { roots, features: scratch(a()), all_features: false, no_default_features: false, tests };
        let target = mac();
        let host = mac();
        let mut res = Resolution::new(&lock, &target, &host, &ask, Resolver::V2, a());
        if let Err(e) = res.member(root, facts.clone()) {
            panic!("{e}");
        }
        for _ in 0..8 {
            match res.pass() {
                Ok(Pass::Done(graph)) => {
                    let lines: Vs<Txt> = lines(&graph).iter().filter(|line| line.starts_with("pkg ")).cloned().collect();
                    return join(lines.as_slice(), " | ");
                }
                Ok(Pass::Partial(partial)) => panic!("every manifest is answered, yet {:?} are missing", partial.missing()),
                Ok(Pass::Need(needs)) => {
                    for id in needs.iter() {
                        assert_eq!(*id, rand, "only rand is asked for");
                        if let Err(e) = res.package(*id, Some(pkg("rand").facts())) {
                            panic!("{e}");
                        }
                    }
                }
                Err(e) => panic!("{e}"),
            }
        }
        panic!("no fixpoint in 8 passes");
    };
    // A mismatch shows both graphs (`assert_eq!`); nothing is printed on a pass.
    let test = graph_for(true);
    assert_eq!(
        test.as_str(),
        "pkg 1.0.0 lib target [] ->  | pkg 1.0.0 test target [] -> rand=rand | pkg 1.0.0 integration-test:a target [] -> pkg=pkg,rand=rand | pkg 1.0.0 integration-test:b target [] -> pkg=pkg,rand=rand | pkg 1.0.0 integration-test:c target [] -> pkg=pkg,rand=rand | pkg 1.0.0 example:e target [] -> pkg=pkg,rand=rand | pkg 1.0.0 bench:x target [] -> pkg=pkg,rand=rand"
    );
    let run = graph_for(false);
    assert_eq!(run.as_str(), "pkg 1.0.0 lib target [] -> ");
}

/// Rule 3: `default-features = false` drops `default`; another entry with defaults unifies it
/// back.
#[test]
fn defaults_and_their_unification() {
    let s = pkg("s").feature("default", &["std"]).feature("std", &[]);
    let alone = [pkg("app").member().dep(dep("s").no_default()), s.clone()];
    assert_eq!(features_of(&ok(&alone, &opts(Resolver::V2)), "s "), fixture(["s 1.0.0 lib target [] -> ".own()]));
    let both = [pkg("app").member().dep(dep("s").no_default()).dep(dep("b")), pkg("b").dep(dep("s")), s];
    assert_eq!(features_of(&ok(&both, &opts(Resolver::V2)), "s "), fixture(["s 1.0.0 lib target [default,std] -> ".own()]));
}

/// Rule 4: the command line's flags.
#[test]
fn command_line_flags() {
    let world = [
        pkg("app").member().feature("default", &["a"]).feature("a", &[]).feature("b", &["s/x"]).dep(dep("s")),
        pkg("s").feature("x", &[]).feature("y", &[]),
    ];
    let mut o = opts(Resolver::V2);
    o.no_default_features = true;
    assert_eq!(features_of(&ok(&world, &o), "app "), fixture(["app 1.0.0 lib target [] -> s=s".own()]));
    o.features = fixture(["b".own(), "s/y".own()]);
    let got = ok(&world, &o);
    assert_eq!(features_of(&got, "app "), fixture(["app 1.0.0 lib target [b] -> s=s".own()]));
    assert_eq!(features_of(&got, "s "), fixture(["s 1.0.0 lib target [x,y] -> ".own()]));
    let mut all = opts(Resolver::V2);
    all.all_features = true;
    assert_eq!(features_of(&ok(&world, &all), "app "), fixture(["app 1.0.0 lib target [a,b,default] -> s=s".own()]));
    let mut none = opts(Resolver::V2);
    none.features = fixture(["nope".own()]);
    assert!(matches!(solve(&world, &none), Err(UnitError::NoRootHasFeature { .. })));
}

/// Rule 5: a diamond unifies into one unit with both features.
#[test]
fn diamond_unifies() {
    let world = [
        pkg("app").member().dep(dep("b")).dep(dep("c")),
        pkg("b").dep(dep("d").features(&["one"])),
        pkg("c").dep(dep("d").features(&["two"])),
        pkg("d").feature("one", &[]).feature("two", &[]).feature("three", &[]),
    ];
    assert_eq!(features_of(&ok(&world, &opts(Resolver::V2)), "d "), fixture(["d 1.0.0 lib target [one,two] -> ".own()]));
}

#[test]
fn diamond_weak_activation_and_feature_cycles_are_order_independent() {
    let mut world = [
        pkg("app").member().dep(dep("left")).dep(dep("right")),
        pkg("left").dep(dep("shared").features(&["enable"])),
        pkg("right").dep(dep("shared").features(&["weak"])),
        pkg("shared").dep(dep("foo").optional())
            .feature("enable", &["dep:foo"])
            .feature("weak", &["again", "foo?/simd"])
            .feature("again", &["weak"]),
        pkg("foo").feature("simd", &[]),
    ];
    let options = opts(Resolver::V2);
    let first = crate::must_ok(solve(&world, &options), "resolve diamond");
    let output = lines(&first);
    assert_eq!(features_of(&output, "shared "), fixture(["shared 1.0.0 lib target [again,enable,weak] -> foo=foo".own()]));
    assert_eq!(features_of(&output, "foo "), fixture(["foo 1.0.0 lib target [simd] -> ".own()]));
    world[0].deps.as_mut_slice().reverse();
    world[3].features.as_mut_slice().reverse();
    let reversed = crate::must_ok(solve_by(&world, &options, &mut |_| 0), "reverse declarations and work order");
    assert_eq!(first.units, reversed.units);
    // Lock IDs are file positions. Compare resolved identities after changing those positions.
    world.reverse();
    assert_eq!(ok(&world, &options), output);
}

#[test]
fn duplicate_lock_identity_and_conflicting_manifest_answers_are_rejected() {
    assert!(fixture_lock(&[pkg("app").member(), pkg("app").member()]).is_err());
    let text = lock_text(&[pkg("app").member()]);
    let lock = crate::must_ok(Lock::read(text.as_bytes(), a()), "one lock slot");
    let target = mac();
    let id = LockId(0);
    let ask = Ask { roots: fixture([id]), features: scratch(a()), all_features: false, no_default_features: false, tests: false };
    let mut res = Resolution::new(&lock, &target, &target, &ask, Resolver::V2, a());
    let mut facts = pkg("app").feature("default", &["fast"]).feature("fast", &[]).facts();
    facts.features.as_mut_slice().reverse();
    crate::must_ok(res.member(id, facts), "directly supplied definitions in declaration order");
    assert!(matches!(res.package(id, Some(pkg("other").facts())),
        Err(UnitError::PackageMismatch { id: slot, locked, supplied })
            if slot == id && locked.as_str() == "app" && supplied.as_str() == "other"));
    let repeated = pkg("app").feature("fast", &[]).feature("fast", &["default"]).facts();
    assert!(matches!(res.member(id, repeated), Err(UnitError::DuplicateFeature { feature, .. }) if feature.as_str() == "fast"));
    for other in [pkg("app").member().version("2.0.0"), pkg("app")] {
        let other_lock = crate::must_ok(fixture_lock(&[other]), "different version or source");
        let mut dst = Resolution::new(&other_lock, &target, &target, &ask, Resolver::V2, a());
        assert!(matches!(crate::must_err(res.move_packages_into(&mut dst), "incompatible locks"), UnitError::IncompatibleLocks));
    }
    // Failed replacements and transfers leave the previous answer intact.
    let Pass::Done(graph) = crate::must_ok(res.pass(), "previous answer") else { panic!("missing app") };
    assert_eq!(lines(&graph), fixture(["app 1.0.0 lib target [default,fast] -> ".own()]));
    let shifted = crate::format_cap(a(), format_args!("# generated lock\n{}", text.as_str()));
    let same = crate::must_ok(Lock::read(shifted.as_bytes(), a()), "same table with a comment");
    let mut dst = Resolution::new(&same, &target, &target, &ask, Resolver::V2, a());
    crate::must_ok(res.move_packages_into(&mut dst), "package identity ignores source line numbers");
    let Pass::Done(moved) = crate::must_ok(dst.pass(), "transferred answer") else { panic!("missing transferred app") };
    assert_eq!(graph.units, moved.units);
}

/// Rule 6 and 12: under resolver 1 a build-dependency's features reach the normal dependency
/// of the same package; under 2 the host side keeps its own.
#[test]
fn resolver_1_against_2_on_a_build_dependency() {
    let world = [
        pkg("app").member().build().dep(dep("s")).dep(dep("s").build().features(&["std"])),
        pkg("s").feature("std", &[]),
    ];
    assert_eq!(
        ok(&world, &opts(Resolver::V1)),
        fixture([
            "app 1.0.0 lib target [] -> s=s".own(),
            "app 1.0.0 build host [] -> s=s".own(),
            "s 1.0.0 lib target [std] -> ".own(),
            "s 1.0.0 lib host [std] -> ".own(),
        ])
    );
    assert_eq!(
        ok(&world, &opts(Resolver::V2)),
        fixture([
            "app 1.0.0 lib target [] -> s=s".own(),
            "app 1.0.0 build host [] -> s=s".own(),
            "s 1.0.0 lib target [] -> ".own(),
            "s 1.0.0 lib host [std] -> ".own(),
        ])
    );
    let graph = match solve(&world, &opts(Resolver::V2)) {
        Ok(g) => g,
        Err(e) => panic!("{e}"),
    };
    let lib = &graph.units[0];
    assert_eq!(lib.build_script.map(|b| graph.units[b.index()].kind.clone()), Some(UnitKind::BuildScript));
}

#[test]
fn scriptless_build_dependencies_do_not_enable_proc_macro_features() {
    let world = [
        pkg("app").member().dep(dep("m")).dep(dep("shared").build().features(&["extra"])),
        pkg("m").proc_macro().dep(dep("shared")),
        pkg("shared").feature("extra", &[]),
    ];
    for resolver in [Resolver::V2, Resolver::V3] {
        let got = ok(&world, &opts(resolver));
        assert_eq!(features_of(&got, "shared "), fixture(["shared 1.0.0 lib host [] -> ".own()]));
    }
}

/// Rule 6: a proc macro's dependencies are on the host, with their own features.
#[test]
fn proc_macro_dependencies_are_decoupled() {
    let world = [
        pkg("app").member().dep(dep("m")).dep(dep("s")),
        pkg("m").proc_macro().dep(dep("s").features(&["full"])),
        pkg("s").feature("full", &[]),
    ];
    let got = ok(&world, &opts(Resolver::V2));
    assert_eq!(
        got,
        fixture([
            "app 1.0.0 lib target [] -> m=m,s=s".own(),
            "m 1.0.0 proc-macro host [] -> s=s".own(),
            "s 1.0.0 lib target [] -> ".own(),
            "s 1.0.0 lib host [full] -> ".own(),
        ])
    );
    let graph = match solve(&world, &opts(Resolver::V2)) {
        Ok(g) => g,
        Err(e) => panic!("{e}"),
    };
    assert!(graph.units[1].cfg.iter().any(|c| c.name.as_str() == "proc_macro"));
}

/// A member proc macro's library test harness is built for the host with the host side's
/// features, as the proc macro is (cargo compiles a host target, a proc macro's, for the host
/// whatever `--target` says): `app` turns on `s/asm` for the target, `m` (a member proc macro)
/// depends on `s` and has `v` as a dev-dependency with `dev`; `m`'s harness and `m` itself
/// share the host's `s`, never with the target's `asm`, and only the harness has `v` (with
/// `dev`); the build-dependency `b` of `app` is the host's too, on the host's `s`, without
/// `asm`. Before: the harness was a target unit on the target's `s` with `asm` (tempo's
/// precompiles-macros harness reached alloy-primitives with the node's `asm-keccak`,
/// check-g044908). CONTROL: without tests, no harness and no `v`.
#[test]
fn a_proc_macro_test_harness_is_on_the_host_side() {
    let world = [
        pkg("app").member().build().dep(dep("m")).dep(dep("s").features(&["asm"])).dep(dep("b").build()),
        pkg("m").member().proc_macro().dep(dep("s")).dep(dep("v").dev().features(&["dev"])),
        pkg("s").feature("asm", &[]),
        pkg("v").feature("dev", &[]),
        pkg("b").dep(dep("s")),
    ];
    let got = ok(&world, &Opts { tests: true, ..opts(Resolver::V2) });
    for line in ["m 1.0.0 proc-macro host [] -> s=s", "s 1.0.0 lib host [] -> ", "s 1.0.0 lib target [asm] -> ", "v 1.0.0 lib host [dev] -> ", "b 1.0.0 lib host [] -> s=s"] {
        assert!(got.iter().any(|l| l == line), "no `{line}` in {got:#?}");
    }
    let harness: Vs<&Txt> = got.iter().filter(|l| l.starts_with("m 1.0.0 test ")).collect();
    assert_eq!(harness.len(), 1, "one harness: {got:#?}");
    assert!(harness[0].starts_with("m 1.0.0 test host [] -> ") && harness[0].contains("s=s") && harness[0].contains("v=v"), "the harness is a host unit on `s` and `v`: {got:#?}");
    assert_eq!(got.iter().filter(|l| l.starts_with("s 1.0.0 lib host")).count(), 1, "one host `s`, shared by m, its harness and b: {got:#?}");
    assert!(!got.iter().any(|l| l.contains(" host ") && l.contains("asm")), "no host unit has `asm`: {got:#?}");
    let without = ok(&world, &opts(Resolver::V2));
    assert!(!without.iter().any(|l| l.starts_with("m 1.0.0 test") || l.starts_with("v ")), "CONTROL: no harness, no `v`: {without:#?}");
}

/// Rule 7 under resolver 2: a dependency for another platform takes no part, its features
/// included; resolver 1 counts its features though it builds nothing for it.
#[test]
fn target_specific_dependencies() {
    let world = [
        pkg("app").member().dep(dep("s")).dep(dep("s").on("cfg(windows)").features(&["win"])).dep(dep("w").on("cfg(windows)")),
        pkg("s").feature("win", &[]),
        pkg("w"),
    ];
    assert_eq!(ok(&world, &opts(Resolver::V2)), fixture(["app 1.0.0 lib target [] -> s=s".own(), "s 1.0.0 lib target [] -> ".own()]));
    assert_eq!(features_of(&ok(&world, &opts(Resolver::V1)), "s "), fixture(["s 1.0.0 lib target [win] -> ".own()]));
    let on_windows = Opts { target: windows(), ..opts(Resolver::V2) };
    let got = ok(&world, &on_windows);
    assert_eq!(features_of(&got, "s "), fixture(["s 1.0.0 lib target [win] -> ".own()]));
    assert_eq!(features_of(&got, "w "), fixture(["w 1.0.0 lib target [] -> ".own()]));
    // A target name.
    let named = [pkg("app").member().dep(dep("w").on("x86_64-pc-windows-msvc")), pkg("w")];
    assert_eq!(ok(&named, &opts(Resolver::V2)).len(), 1);
    assert_eq!(ok(&named, &on_windows).len(), 2);
}

/// Rule 6 and 8: dev-dependencies count only with tests; the planted leak is caught.
#[test]
fn dev_dependencies_only_with_tests() {
    let world = [
        pkg("app").member().dep(dep("s")).dep(dep("s").dev().features(&["dev"])).dep(dep("t").dev()),
        pkg("s").feature("dev", &[]),
        pkg("t"),
    ];
    let calm = ok(&world, &opts(Resolver::V2));
    assert_eq!(calm, fixture(["app 1.0.0 lib target [] -> s=s".own(), "s 1.0.0 lib target [] -> ".own()]));
    let leaked = ok(&world, &Opts { plant: Plant::DevLeaks, ..opts(Resolver::V2) });
    assert_ne!(features_of(&leaked, "s "), features_of(&calm, "s "), "the planted leak went unseen");
    let tests = ok(&world, &Opts { tests: true, ..opts(Resolver::V2) });
    assert_eq!(
        tests,
        fixture([
            "app 1.0.0 lib target [] -> s=s".own(),
            "app 1.0.0 test target [] -> s=s,t=t".own(),
            "s 1.0.0 lib target [dev] -> ".own(),
            "t 1.0.0 lib target [] -> ".own(),
        ])
    );
}

#[test]
fn selected_members_dev_features_stay_out_of_their_host_builds() {
    let world = [
        pkg("app").member().build().dep(dep("p").build()),
        pkg("p").member().dep(dep("shared")).dep(dep("shared").dev().features(&["dev"])),
        pkg("shared").feature("dev", &[]),
    ];
    for resolver in [Resolver::V2, Resolver::V3] {
        let got = ok(&world, &Opts { tests: true, ..opts(resolver) });
        assert_eq!(
            features_of(&got, "shared "),
            fixture(["shared 1.0.0 lib target [dev] -> ".own(), "shared 1.0.0 lib host [] -> ".own()])
        );
    }
}

#[test]
fn normal_and_build_edges_can_close_unit_cycles() {
    let normal = [pkg("app").member().dep(dep("h")), pkg("h").dep(dep("app"))];
    let build = [pkg("app").member().build().dep(dep("h").build()), pkg("h").dep(dep("app"))];
    for resolver in [Resolver::V1, Resolver::V2] {
        assert!(matches!(solve(&normal, &opts(resolver)), Err(UnitError::Cycle { .. })));
        assert!(matches!(solve(&build, &opts(resolver)), Err(UnitError::Cycle { .. })));
    }
}

#[test]
fn self_cycles_and_cycles_reached_only_through_tests_are_refused() {
    let direct = [pkg("app").member().dep(dep("app"))];
    let script = [pkg("app").member().build().dep(dep("app").build())];
    let via_dev = [
        pkg("app").member().dep(dep("helper").dev()),
        pkg("helper").dep(dep("other")),
        pkg("other").dep(dep("helper")),
    ];
    for resolver in [Resolver::V1, Resolver::V2, Resolver::V3] {
        let mut options = opts(resolver);
        assert!(matches!(solve(&direct, &options), Err(UnitError::Cycle { .. })));
        assert!(matches!(solve(&script, &options), Err(UnitError::Cycle { .. })));
        assert_eq!(ok(&via_dev, &options), fixture(["app 1.0.0 lib target [] -> ".own()]));
        options.tests = true;
        assert!(matches!(solve(&via_dev, &options), Err(UnitError::Cycle { .. })));
    }
}

/// Rule 8, Cargo's "Development dependencies": "Dev-dependencies are not used when compiling a
/// package for building, but are used for compiling tests, examples, and benchmarks." A
/// dev-dependency that itself depends on the package under test (a test helper) is no cycle:
/// the library's test unit depends on the helper, and the helper on the library's normal unit:
/// two units of one package.
#[test]
fn a_dev_dependency_on_the_tested_library_is_two_units_not_a_cycle() {
    let world = [pkg("app").member().dep(dep("h").dev()), pkg("h").dep(dep("app"))];
    assert_eq!(
        ok(&world, &Opts { tests: true, ..opts(Resolver::V2) }),
        fixture([
            "app 1.0.0 lib target [] -> ".own(),
            "app 1.0.0 test target [] -> h=h".own(),
            "h 1.0.0 lib target [] -> app=app".own(),
        ])
    );
}

/// Rule 9 and 10: a renamed entry is called by its key; two locked versions are told apart by
/// the requirement.
#[test]
fn renamed_and_two_versions() {
    let world = [
        pkg("app").member().dep(dep("s").req("1")).dep(dep("s-two").package("s").req("2").features(&["new"])),
        pkg("s"),
        pkg("s").version("2.0.0").feature("new", &[]),
    ];
    assert_eq!(
        ok(&world, &opts(Resolver::V2)),
        fixture([
            "app 1.0.0 lib target [] -> s=s,s_two=s".own(),
            "s 1.0.0 lib target [] -> ".own(),
            "s 2.0.0 lib target [new] -> ".own(),
        ])
    );
}

/// Every version occurs twice. Registry aliases select by requirement, git aliases by
/// URL, and the lock entries themselves need both version and source.
#[test]
fn large_parent_row_selects_registry_versions_and_git_urls() {
    let mut text = buffer();
    let mut tables = buffer();
    let mut app = pkg("app").member().facts();
    let mut expected = scratch(a());
    with alloc = a() { text.push_str("version = 4\n[[package]]\nname = 'app'\nversion = '1.0.0'\ndependencies = [\n"); }
    for minor in (0u32..256).rev() {
        let url = crate::format_cap(a(), format_args!("https://example.com/repo-{minor}"));
        let git = crate::format_cap(a(), format_args!("git+{url}.git"));
        for source in ["registry+https://example.com/index", git.as_str()] {
            with alloc = a() {
                text.push_str(&crate::format_cap(a(), format_args!("'foo 1.{minor}.0 ({source})',\n")));
                tables.push_str(&crate::format_cap(a(), format_args!("[[package]]\nname = 'foo'\nversion = '1.{minor}.0'\nsource = '{source}")));
                if source == git.as_str() {
                    tables.push_str("#0123456789abcdef0123456789abcdef01234567");
                }
                tables.push_str("'\n");
            }
        }
        // Request only one of each pair so a wrong source shows up in Pass::Need.
        let first = 1 + 2 * (255 - minor);
        let source = if minor % 2 == 0 {
            expected.push(LockId(first));
            DepSource::Registry { req: Some(crate::format_cap(a(), format_args!("=1.{minor}.0"))) }
        } else {
            expected.push(LockId(first + 1));
            DepSource::Git { url }
        };
        app.deps.push(Dep {
            key: crate::format_cap(a(), format_args!("alias_{minor}")),
            package: t("foo"),
            kind: DepKind::Normal,
            platform: None,
            optional: false,
            default_features: true,
            features: scratch(a()),
            source,
            artifact: None,
        });
    }
    with alloc = a() {
        text.push_str("]\n");
        text.push_str(tables.as_str());
    }
    let lock = crate::must_ok(Lock::read(text.as_bytes(), a()), "fully qualified parent row");
    let target = mac();
    let ask = Ask { roots: fixture([LockId(0)]), features: scratch(a()), all_features: false, no_default_features: false, tests: false };
    let mut res = Resolution::new(&lock, &target, &target, &ask, Resolver::V2, a());
    crate::must_ok(res.member(LockId(0), app), "app");
    let Pass::Need(ids) = crate::must_ok(res.pass(), "resolve aliases") else { panic!("expected unanswered children") };
    assert_eq!(ids, expected);
}

#[test]
fn git_revisions_resolve_both_object_formats_and_refuse_invalid_fragments() {
    let sha256 = "abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789";
    let lock_text = |oid: &str| crate::format_cap(a(), format_args!(
        "[[package]]\nname='app'\nversion='1.0.0'\ndependencies=['foo']\n\
         [[package]]\nname='foo'\nversion='1.0.0'\nsource='git+https://host/foo?rev={oid}#{oid}'\n"
    ));
    let target = mac();
    let ask = Ask { roots: fixture([LockId(0)]), features: scratch(a()), all_features: false, no_default_features: false, tests: false };
    for oid in [&sha256[..40], sha256] {
        let text = lock_text(oid);
        let lock = crate::must_ok(Lock::read(text.as_bytes(), a()), "full Git object ID");
        let mut res = Resolution::new(&lock, &target, &target, &ask, Resolver::V2, a());
        let app = |url| {
            let mut p = pkg("app").member().dep(dep("foo")).facts();
            p.deps[0].source = DepSource::Git { url };
            p
        };
        for bad in ["https://host/foo#abc", "https:///foo", "https://host/foo?rev="] {
            assert!(matches!(res.member(LockId(0), app(t(bad))), Err(UnitError::NotLocked { .. })));
        }
        let mut url = crate::format_cap(a(), format_args!("https://host/foo?rev={oid}"));
        url.as_mut_str()["https://host/foo?rev=".len()..].make_ascii_uppercase();
        crate::must_ok(res.member(LockId(0), app(url)), "full rev selector");
        assert!(matches!(res.pass(), Ok(Pass::Need(ids)) if ids.as_slice() == &[LockId(1)]));
    }
    for invalid in [
        "", "abc", &sha256[..39], &sha256[..41], &sha256[..63],
        "Abcdef0123456789abcdef0123456789abcdef01",
        "abcdef0123456789abcdef0123456789abcdef0123456789abcdef01234567890",
        "abcdef0123456789abcdef0123456789abcdef0g",
        "abcdef0123456789abcdef0123456789abcdef0123456789abcdef012345678g",
    ] {
        assert!(Lock::read(lock_text(invalid).as_bytes(), a()).is_err());
    }
    // Direct package facts normalize `file:/...` to match canonical `file:///...` lock entries.
    let file_lock = crate::format_cap(a(), format_args!(
        "[[package]]\nname='app'\nversion='1.0.0'\ndependencies=['foo']\n\
         [[package]]\nname='foo'\nversion='1.0.0'\nsource='git+file:///tmp/repo?branch=main#{sha256}'\n"
    ));
    let lock = crate::must_ok(Lock::read(file_lock.as_bytes(), a()), "file lock");
    let mut res = Resolution::new(&lock, &target, &target, &ask, Resolver::V2, a());
    let mut p = pkg("app").member().dep(dep("foo")).facts();
    p.deps[0].source = DepSource::Git { url: t("file:/tmp/repo?branch=main") };
    crate::must_ok(res.member(LockId(0), p), "normalized file URL");
    assert!(matches!(res.pass(), Ok(Pass::Need(ids)) if ids.as_slice() == &[LockId(1)]));
}

#[test]
fn normalized_git_ties_do_not_fall_back_to_a_path_or_an_unrelated_parent() {
    let text = r#"
[[package]]
name = "app"
version = "1.0.0"
dependencies = ["foo 1.0.0 (git+https://host/foo#aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)", "foo 1.0.0 (git+https://host/foo.git#bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb)", "foo 2.0.0"]
[[package]]
name = "foo"
version = "1.0.0"
source = "git+https://host/foo.git#bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
[[package]]
name = "foo"
version = "2.0.0"
[[package]]
name = "foo"
version = "1.0.0"
source = "git+https://host/foo#aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
[[package]]
name = "foo"
version = "1.0.0"
source = "git+https://host/other#cccccccccccccccccccccccccccccccccccccccc"
"#;
    let lock = crate::must_ok(Lock::read(text.as_bytes(), a()), "lock");
    let target = mac();
    let ask = Ask { roots: fixture([LockId(0)]), features: scratch(a()), all_features: false, no_default_features: false, tests: false };
    let mut res = Resolution::new(&lock, &target, &target, &ask, Resolver::V2, a());
    let app = |url: &str| {
        let mut p = pkg("app").member().dep(dep("foo")).facts();
        p.deps[0].source = DepSource::Git { url: t(url) };
        p
    };
    crate::must_ok(res.member(LockId(0), app("https://host/foo")), "app");
    assert!(matches!(res.pass(), Err(UnitError::AmbiguousLock { .. })));
    crate::must_ok(res.member(LockId(0), app("https://host/other")), "replacement answer");
    assert!(matches!(res.pass(), Ok(Pass::Need(ids)) if ids.as_slice() == &[LockId(2)]));
}

#[test]
fn registry_ties_are_ambiguous_in_either_order_and_singletons_still_check_requirements() {
    for versions in [["1.0.0", "1.1.0"], ["1.1.0", "1.0.0"]] {
        let text = crate::format_cap(a(), format_args!(
            "[[package]]\nname='app'\nversion='1.0.0'\ndependencies=['foo 1.0.0','foo 1.1.0','bar']\n\
             [[package]]\nname='foo'\nversion='{}'\nsource='registry+https://example.com'\n\
             [[package]]\nname='foo'\nversion='{}'\nsource='registry+https://example.com'\n\
             [[package]]\nname='bar'\nversion='1.0.0'\n",
            versions[0], versions[1]
        ));
        let lock = crate::must_ok(Lock::read(text.as_bytes(), a()), "lock");
        let target = mac();
        let ask = Ask { roots: fixture([LockId(0)]), features: scratch(a()), all_features: false, no_default_features: false, tests: false };
        let resolve = |name: &str, req: &str| {
            let mut res = Resolution::new(&lock, &target, &target, &ask, Resolver::V2, a());
            crate::must_ok(res.member(LockId(0), pkg("app").member().dep(dep(name).req(req)).facts()), "app");
            res.pass()
        };
        assert!(matches!(resolve("foo", "^1"), Err(UnitError::AmbiguousLock { .. })));
        assert!(matches!(resolve("foo", "invalid"), Err(UnitError::Requirement { .. })));
        let expected = if versions[0] == "1.1.0" { LockId(1) } else { LockId(2) };
        assert!(matches!(resolve("foo", ">=1.1, <2"), Ok(Pass::Need(ids)) if ids.as_slice() == &[expected]));
        assert!(matches!(resolve("bar", "=2.0.0"), Err(UnitError::NotLocked { .. })));
        assert!(matches!(resolve("bar", "invalid"), Err(UnitError::Requirement { .. })));
    }
}

/// Compare the indexed selection against the semver predicate over the entire parent row.
#[test]
fn registry_selection_agrees_with_semver_on_prereleases_and_builds() {
    let versions = [
        "1.2.4-alpha", "1.2.3-beta.10", "0.2.1", "1.2.3-beta.2", "1.2.3+linux",
        "0.0.4", "1.3.0-alpha", "0.2.0-alpha", "1.2.3+mac", "2.0.0", "0.0.3", "1.3.1",
    ];
    let mut text = buffer();
    with alloc = a() {
        text.push_str("[[package]]\nname='app'\nversion='1.0.0'\ndependencies=[\n");
        for version in versions {
            text.push_str(&crate::format_cap(a(), format_args!("'foo {version}',\n")));
        }
        text.push_str("]\n");
        for version in versions {
            text.push_str(&crate::format_cap(a(), format_args!("[[package]]\nname='foo'\nversion='{version}'\nsource='registry+https://example.com'\n")));
        }
    }
    let lock = crate::must_ok(Lock::read(text.as_bytes(), a()), "lock");
    let target = mac();
    let ask = Ask { roots: fixture([LockId(0)]), features: scratch(a()), all_features: false, no_default_features: false, tests: false };
    for req in [
        "*", "0.*", "1.3.*", "=1.2.3+mac", "=1.2.3-beta.2", ">=1.2.3-beta.3, <1.2.3",
        ">=1.2.4-alpha, <1.3.1", ">1.2, <=1.3", "=1.3", ">=2, <1", "^0.0.3", "^0.2",
        "^0.2.0-alpha", "~1.2.4", "~1.3", ">=0.2.0-alpha, <=0.2.0-alpha",
    ] {
        let parsed = crate::must_ok(blaze_semver::VersionReq::parse_in(req, blaze_semver::Limits::CARGO, a()), "requirement");
        let hits: Vs<_> = lock.package(LockId(0)).deps.iter().copied().filter(|id| parsed.matches(&lock.package(*id).version)).collect();
        let mut res = Resolution::new(&lock, &target, &target, &ask, Resolver::V2, a());
        crate::must_ok(res.member(LockId(0), pkg("app").member().dep(dep("foo").req(req)).facts()), "app");
        let result = res.pass();
        match hits.len() {
            0 => assert!(matches!(result, Err(UnitError::NotLocked { .. })), "{req}"),
            1 => assert!(matches!(result, Ok(Pass::Need(ids)) if ids == hits), "{req}"),
            2.. => assert!(matches!(result, Err(UnitError::AmbiguousLock { .. })), "{req}"),
        }
    }
}

/// Binaries depend on their package's library.
#[test]
fn bins_depend_on_their_library() {
    let world = [pkg("app").member().bin("cli").dep(dep("here")), pkg("here")];
    let graph = match solve(&world, &opts(Resolver::V2)) {
        Ok(g) => g,
        Err(e) => panic!("{e}"),
    };
    assert_eq!(
        lines(&graph),
        fixture(["app 1.0.0 lib target [] -> here=here".own(), "app 1.0.0 bin:cli target [] -> app=app,here=here".own(), "here 1.0.0 lib target [] -> ".own()])
    );
}

/// A missing manifest is never guessed and never a graph: the pass is `Partial`, naming the
/// package, and has no units to compile (states.md 35). Its control: the same world with the
/// manifest answered is `Done`.
#[test]
fn a_missing_manifest_is_partial_not_done() {
    let world = [pkg("app").member().bin("cli").dep(dep("gone")), pkg("gone").missing()];
    let partial = match settle_by(&world, &opts(Resolver::V2), &mut |n| n - 1) {
        Ok(Pass::Partial(partial)) => partial,
        Ok(Pass::Done(_)) => panic!("a graph missing a manifest answered Done"),
        Ok(Pass::Need(needs)) => panic!("settled on a need of {needs:?}"),
        Err(e) => panic!("{e}"),
    };
    assert_eq!(partial.missing().len(), 1);
    let control = [pkg("app").member().bin("cli").dep(dep("gone")), pkg("gone")];
    assert!(matches!(settle_by(&control, &opts(Resolver::V2), &mut |n| n - 1), Ok(Pass::Done(_))));
}

/// Rule 6's defaults.
#[test]
fn resolver_defaults() {
    let ed = |syntax| Some(PackageEdition { syntax, blaze: None });
    assert_eq!(Resolver::of(None, ed(Edition::Edition2018)), Ok(Resolver::V1));
    assert_eq!(Resolver::of(None, ed(Edition::Edition2021)), Ok(Resolver::V2));
    assert_eq!(Resolver::of(None, ed(Edition::Edition2024)), Ok(Resolver::V3));
    assert_eq!(Resolver::of(None, None), Ok(Resolver::V1));
    assert_eq!(Resolver::of(Some("2"), ed(Edition::Edition2015)), Ok(Resolver::V2));
    assert!(Resolver::of(Some("4"), None).is_err());
}

/// Rule 7's predicates on a platform's cfgs.
#[test]
fn cfg_predicates() {
    let m = mac();
    let holds = |p: &str| m.holds(&Platform::parse(p, a()));
    assert_eq!(holds("cfg(unix)"), Ok(true));
    assert_eq!(holds("cfg (unix)"), Ok(true));
    assert!(holds("cfg(unix").is_err());
    assert_eq!(holds("cfg(all(unix, not(windows)))"), Ok(true));
    assert_eq!(holds("cfg(any(windows, target_os = \"linux\"))"), Ok(false));
    assert_eq!(holds("cfg(target_os = \"macos\")"), Ok(true));
    assert_eq!(holds("aarch64-apple-darwin"), Ok(true));
    assert!(holds("cfg(all(unix,").is_err());
}

/// Unit cfgs: platform, features, `debug_assertions`, `test`.
#[test]
fn unit_cfgs() {
    let world = [pkg("app").member().feature("default", &["x"]).feature("x", &[])];
    let graph = match solve(&world, &Opts { tests: true, ..opts(Resolver::V2) }) {
        Ok(g) => g,
        Err(e) => panic!("{e}"),
    };
    let text = |u: usize| -> Vs<Txt> {
        graph.units[u]
            .cfg
            .iter()
            .map(|c| match &c.value {
                Some(v) => crate::format_cap(a(), format_args!("{}=\"{}\"", c.name, v)),
                None => c.name.own(),
            })
            .collect()
    };
    // The test unit unwinds whatever the profile says. This is Cargo's rule, quoted at resolve.rs
    // `unit_cfg`: "Tests, benchmarks, build scripts, and proc macros ignore the `panic`
    // setting"; `ignores_profile_panic` asks it. So it carries `panic = "unwind"` although
    // `mac()` lists no panic atom.
    assert_eq!(
        text(1).as_slice(),
        [
            "debug_assertions",
            "feature=\"default\"",
            "feature=\"x\"",
            "panic=\"unwind\"",
            "target_arch=\"aarch64\"",
            "target_os=\"macos\"",
            "test",
            "unix"
        ]
    );
    // The library unit is not a test. It keeps what the profile's desc says: no `test`, and no
    // panic atom, since `mac()` lists none.
    assert!(!text(0).as_slice().contains(&"test".own()));
    assert!(!text(0).iter().any(|atom| atom.starts_with("panic")), "a non-test unit's panic is the profile's: {:?}", text(0));
}

/// A drawn workspace: packages `p0..pn`, each depending only on later ones, with features whose
/// values name what exists; `p0` is the one member.
fn draw_world(tape: &Tape) -> Vs<P> {
    let n = 2 + tape.index(5, "packages");
    let mut world: Vs<P> = (0..n).map(|i| pkg(&crate::format_cap(a(), format_args!("p{i}")))).collect();
    world[0].member = true;
    for i in (0..n).rev() {
        world[i].proc_macro = i > 0 && tape.index(5, "proc-macro") == 0;
        world[i].build = tape.index(4, "build script") == 0;
        for j in i + 1..n {
            if tape.index(3, "depends") != 0 {
                continue;
            }
            let child_features: Vs<Txt> = world[j].features.iter().map(|f| f.0.clone()).collect();
            let mut d = dep(&crate::format_cap(a(), format_args!("p{j}")));
            d.optional = tape.bool("optional");
            d.default_features = tape.bool("defaults");
            d.kind = match tape.index(4, "kind") {
                0 => DepKind::Build,
                1 if i == 0 => DepKind::Dev,
                _ => DepKind::Normal,
            };
            if tape.index(4, "platform") == 0 {
                d.platform = Some(tape.one_of(&["cfg(windows)", "cfg(unix)"], "which").own());
            }
            if !child_features.is_empty() && tape.bool("wants a feature") {
                d.features.push(tape.one_of(child_features.as_slice(), "feature").clone());
            }
            world[i].deps.push(d);
        }
        let nf = tape.index(4, "features");
        for k in 0..nf {
            let mut values: Vs<Txt> = scratch(a());
            for _ in 0..tape.index(3, "values") {
                let deps = world[i].deps.clone();
                match tape.index(4, "value kind") {
                    0 if k > 0 => values.push(crate::format_cap(a(), format_args!("f{}", tape.index(k, "earlier feature")))),
                    1 if deps.iter().any(|d| d.optional) => {
                        let opt: Vs<&D> = deps.iter().filter(|d| d.optional).collect();
                        values.push(crate::format_cap(a(), format_args!("dep:{}", tape.one_of(opt.as_slice(), "dep").key)));
                    }
                    2 | 3 if !deps.is_empty() => {
                        let d = tape.one_of(deps.as_slice(), "dep");
                        let j: usize = crate::must_ok(d.key[1..].parse(), "p<j>");
                        let fs: Vs<Txt> = world[j].features.iter().map(|f| f.0.clone()).collect();
                        if fs.is_empty() {
                            continue;
                        }
                        let weak = if d.optional && tape.bool("weak") { "?" } else { "" };
                        values.push(crate::format_cap(a(), format_args!("{}{weak}/{}", d.key, tape.one_of(fs.as_slice(), "dep feature"))));
                    }
                    _ => {}
                }
            }
            world[i].features.push((crate::format_cap(a(), format_args!("f{k}")), values));
        }
        if !world[i].features.is_empty() && tape.bool("has default") {
            let f = tape.one_of(world[i].features.as_slice(), "default").0.clone();
            world[i].features.push(("default".own(), fixture([f])));
        }
    }
    world
}

/// A unit's identity in the properties: everything but features and deps.
fn identity(line: &str) -> &str {
    line.split(" [").next().unwrap_or(line)
}

fn feature_list(line: &str) -> Vs<&str> {
    let inner = line.split(" [").nth(1).and_then(|s| s.split(']').next()).unwrap_or("");
    inner.split(',').filter(|s| !s.is_empty()).collect()
}

/// Property: enabling a root feature (or tests) removes no unit and no feature.
#[test]
fn enabling_a_feature_removes_nothing() {
    blaze_sim::check(Config::cases(400), |tape| {
        let world = draw_world(tape);
        let resolver = *tape.one_of(&[Resolver::V1, Resolver::V2], "resolver");
        let root_features: Vs<Txt> = world[0].features.iter().map(|f| f.0.clone()).collect();
        let mut small = opts(resolver);
        small.no_default_features = tape.bool("no defaults");
        small.tests = tape.bool("tests");
        for f in root_features.iter() {
            if tape.bool("asked") {
                small.features.push(f.clone());
            }
        }
        let mut big = small.clone();
        match tape.index(3, "what grows") {
            0 if !root_features.is_empty() => big.features.push(tape.one_of(root_features.as_slice(), "added").clone()),
            1 => big.tests = true,
            _ => big.no_default_features = false,
        }
        let s = solve(world.as_slice(), &small).map_err(|e| harness(format_args!("{e}")))?;
        let b = solve(world.as_slice(), &big).map_err(|e| harness(format_args!("{e}")))?;
        let (s, b) = (lines(&s), lines(&b));
        for line in s.iter() {
            let Some(bigger) = b.iter().find(|l| identity(l) == identity(line)) else {
                return Err(oracle(format_args!("unit `{}` went away:\n small: {s:?}\n big: {b:?}", identity(line))));
            };
            let have = feature_list(bigger);
            for &f in feature_list(line).iter() {
                if !have.as_slice().contains(&f) {
                    return Err(oracle(format_args!("feature `{f}` of `{}` went away", identity(line))));
                }
            }
        }
        Ok(())
    });
}

/// Property: the graph is a function of the facts, whatever order the work is taken in.
#[test]
fn any_work_order_gives_one_graph() {
    blaze_sim::check(Config::cases(400), |tape| {
        let world = draw_world(tape);
        let mut o = opts(*tape.one_of(&[Resolver::V1, Resolver::V2], "resolver"));
        o.tests = tape.bool("tests");
        let calm = solve(world.as_slice(), &o).map_err(|e| harness(format_args!("{e}")))?;
        let drawn = solve_by(world.as_slice(), &o, &mut |n| tape.index(n, "pick")).map_err(|e| oracle(format_args!("{e}")))?;
        let (calm, drawn) = (lines(&calm), lines(&drawn));
        if calm != drawn {
            return Err(oracle(format_args!("orders differ:\n calm: {calm:?}\n drawn: {drawn:?}")));
        }
        Ok(())
    });
}

/// One case of the dev-dependency property: without tests, under resolver 2, a drawn world
/// gives the graph of the same world with its dev-dependency entries deleted.
fn dev_case(tape: &Tape, plant: Plant) -> Result<(), Broke> {
    let world = draw_world(tape);
    let mut without = world.clone();
    // Deleted with the values naming them (each drawn entry has a key of its own).
    let dev: Vs<Txt> = without[0].deps.iter().filter(|d| d.kind == DepKind::Dev).map(|d| d.key.clone()).collect();
    without[0].deps = without[0].deps.iter().filter(|d| d.kind != DepKind::Dev).cloned().collect();
    for (_, values) in without[0].features.iter_mut() {
        *values = values.iter().filter(|&v| {
            let named = v.strip_prefix("dep:").unwrap_or(v).split(['/', '?']).next().unwrap_or("");
            !dev.iter().any(|k| k == named)
        }).cloned().collect();
    }
    let o = Opts { plant, ..opts(Resolver::V2) };
    let got = solve(world.as_slice(), &o).map_err(|e| harness(format_args!("{e}")))?;
    let want = solve(without.as_slice(), &o).map_err(|e| harness(format_args!("{e}")))?;
    let (got, want) = (lines(&got), lines(&want));
    if got != want {
        return Err(oracle(format_args!("dev-dependencies took part:\n with: {got:?}\n without: {want:?}")));
    }
    Ok(())
}

/// Property: dev-dependencies take no part unless tests are built; the planted leak is found.
#[test]
fn dev_dependencies_take_no_part_without_tests() {
    blaze_sim::check(Config::cases(400), |tape| dev_case(tape, Plant::None));
    let verdict = blaze_sim::search(Config::cases(2000), |tape| dev_case(tape, Plant::DevLeaks));
    assert!(matches!(verdict, blaze_sim::Verdict::Failed(_)), "the planted dev leak went unseen");
}

/// Property: the record is its graph: decoding gives the graph back and encoding that again
/// the same bytes (rule 26), and any work order writes equal bytes (rule 25).
#[test]
fn the_record_round_trips_and_is_one_bytes() {
    blaze_sim::check(Config::cases(400), |tape| {
        let world = draw_world(tape);
        let mut o = opts(*tape.one_of(&[Resolver::V1, Resolver::V2], "resolver"));
        o.tests = tape.bool("tests");
        let calm = solve(world.as_slice(), &o).map_err(|e| harness(format_args!("{e}")))?;
        let drawn = solve_by(world.as_slice(), &o, &mut |n| tape.index(n, "pick")).map_err(|e| oracle(format_args!("{e}")))?;
        let host = mac();
        let encode = |g: &UnitGraph<'static>| record::encode(g, &o.target, &host, a()).map_err(|e| oracle(format_args!("{e}")));
        let bytes = encode(&calm)?;
        if encode(&drawn)? != bytes {
            return Err(oracle(format_args!("two work orders wrote different bytes")));
        }
        let back = record::decode(bytes.as_slice(), a()).map_err(|e| oracle(format_args!("{e}")))?;
        if back.target != o.target || back.host != host {
            return Err(oracle(format_args!("the decoded platforms are not the encoded ones")));
        }
        let back = back.graph;
        if back.units != calm.units || back.resolver != calm.resolver || back.meta != calm.meta {
            return Err(oracle(format_args!("the decoded graph is not the encoded one")));
        }
        if encode(&back)? != bytes {
            return Err(oracle(format_args!("encoding the decoded graph gave other bytes")));
        }
        // Every proper prefix is refused, never read as a smaller graph.
        let cut = tape.index(bytes.len(), "cut");
        if record::decode(&bytes[..cut], a()).is_ok() {
            return Err(oracle(format_args!("a record cut at {cut} of {} decoded", bytes.len())));
        }
        Ok(())
    });
}

/// A two-member workspace's files, `a` asking `b` for `features`; `a`'s manifest carries
/// `extra` (lines that change no resolution: a description, a comment, a key order).
fn workspace_files(features: &str, extra: &str) -> Vs<(Txt, Txt)> {
    fixture([
        ("Cargo.toml".own(), "[workspace]\nmembers = [\"a\", \"b\"]\nresolver = \"2\"\n".own()),
        (
            "a/Cargo.toml".own(),
            crate::format_cap(a(), format_args!("[package]\nname = \"a\"\nversion = \"0.1.0\"\nedition = \"2021\"\n{extra}\n[dependencies]\nb = {{ path = \"../b\", features = [{features}] }}\n")),
        ),
        ("a/src/lib.rs".own(), String::new_in(a())),
        ("b/Cargo.toml".own(), "[package]\nname = \"b\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[features]\nx = []\ny = []\n".own()),
        ("b/src/lib.rs".own(), String::new_in(a())),
    ])
}

/// The layout of in-memory `files` (sorted by path), each read put into `source`.
fn lay_out_files(files: &[(Txt, Txt)], source: &mut record::Source) -> blaze_manifest::layout::Units<'static> {
    use blaze_manifest::layout::{Entry, Layout, Need, Pass as LayoutPass};
    let mut reader = crate::must_ok(Layout::new("", a()), "layout");
    for _ in 0..64 {
        let needs = match crate::must_ok(reader.pass(), "layout pass") {
            LayoutPass::Done(units) => return units,
            LayoutPass::Need(needs) => needs,
        };
        for need in needs.iter() {
            match need {
                Need::Manifest(path) => {
                    let text = files.iter().find(|(p, _)| p == path.as_str()).map(|(_, t)| t.as_str());
                    source.manifest(path, text);
                    crate::must_ok(reader.manifest(path, text), "manifest");
                }
                Need::Listing(dir) => {
                    let mut entries: Vs<Entry<'_>> = scratch(a());
                    for (path, _) in files.iter() {
                        let rest = if dir.is_empty() {
                            path.as_str()
                        } else if let Some(rest) = path.strip_prefix(dir.as_str()).and_then(|suffix| suffix.strip_prefix('/')) {
                            rest
                        } else {
                            continue;
                        };
                        let (name, is_dir) = match rest.find('/') {
                            Some(cut) => (&rest[..cut], true),
                            None => (rest, false),
                        };
                        if !entries.iter().any(|e| e.name == name) {
                            entries.push(Entry { name, is_dir });
                        }
                    }
                    let listed = (!entries.is_empty() || dir.is_empty()).then_some(entries.as_slice());
                    source.listing(dir, listed);
                    reader.listing(dir, listed);
                }
            }
        }
    }
    panic!("no layout in 64 passes");
}

/// The record's bytes and source digest of the workspace of `files`, all members asked.
fn graph_record(files: &[(Txt, Txt)]) -> (Vs<u8>, [u8; 32]) {
    let lock_text = "version = 4\n\n[[package]]\nname = \"a\"\nversion = \"0.1.0\"\ndependencies = [\n \"b\",\n]\n\n[[package]]\nname = \"b\"\nversion = \"0.1.0\"\n";
    let lock = crate::must_ok(Lock::read(lock_text.as_bytes(), a()), "lock");
    let mut source = record::Source::new();
    source.lock(lock_text.as_bytes());
    let units = lay_out_files(files, &mut source);
    let mut roots = scratch(a());
    let mut members = scratch(a());
    for m in units.members.iter() {
        let id = crate::must_some(lock.named(&m.name).next(), "member locked");
        roots.push(id);
        members.push((id, Package::from_member(m, a())));
    }
    let ask = Ask { roots, features: scratch(a()), all_features: false, no_default_features: false, tests: false };
    let target = mac();
    source.resolution(Resolver::V2, members.as_slice(), &[], &[]).platform("target", &target).platform("host", &target).ask(&ask);
    let mut res = Resolution::new(&lock, &target, &target, &ask, Resolver::V2, a());
    members.as_mut_slice().reverse();
    while let Some((id, p)) = members.values_mut().pop() {
        crate::must_ok(res.member(id, p), "member");
    }
    let graph = match crate::must_ok(res.pass(), "pass") {
        Pass::Done(graph) => graph,
        Pass::Need(_) | Pass::Partial(_) => panic!("a workspace of members needs nothing"),
    };
    (crate::must_ok(record::encode(&graph, &target, &target, a()), "its own cfg"), source.finish().0)
}

/// Early cutoff: an edit to a member's manifest that changes no resolution changes the
/// record's source (its key) and leaves its bytes equal, so nothing keyed by the record's
/// digest downstream reruns; the control, an edit that does change resolution, changes them.
#[test]
fn an_edit_that_changes_no_resolution_leaves_the_record_equal() {
    let (before, key_before) = graph_record(workspace_files("\"x\"", "").as_slice());
    let (after, key_after) = graph_record(workspace_files("\"x\"", "# a comment\n\n# another\n").as_slice());
    assert_ne!(key_before, key_after, "the edit must change what was read");
    assert_eq!(before, after, "an edit that changes no resolution changed the record");
    // The metadata crates read as `CARGO_PKG_*` is the one thing kept beyond resolution: a
    // description edit changes the record (record.rs), a comment beside it does not.
    let (described, _) = graph_record(workspace_files("\"x\"", "description = \"now described\"\n").as_slice());
    let (described_again, _) = graph_record(workspace_files("\"x\"", "description = \"now described\" # a comment\n").as_slice());
    assert_ne!(before, described, "a description edit must reach CARGO_PKG_DESCRIPTION");
    assert_eq!(described, described_again, "a comment beside the description changed the record");
    let (asked_more, _) = graph_record(workspace_files("\"x\", \"y\"", "").as_slice());
    assert_ne!(before, asked_more, "the control: asking b for `y` must change the record");
}

/// `[patch.crates-io]` path packages and transitive path dependencies outside `[workspace.members]`
/// resolve via `Resolution::package` (not `Resolution::member`), including multi-version lock
/// disambiguation when one version of a crate is patched to a path package while another remains
/// from crates.io, and never pull in the patched package's dev-dependencies or test harnesses.
#[test]
fn patched_path_package_and_multi_version_disambiguation() {
    let lock_text = "\
version = 4

[[package]]
name = \"app\"
version = \"0.1.0\"
dependencies = [
 \"foo 1.0.0\",
 \"foo 2.0.0\",
]

[[package]]
name = \"foo\"
version = \"1.0.0\"
dependencies = [
 \"helper\",
]

[[package]]
name = \"foo\"
version = \"2.0.0\"
source = \"registry+https://github.com/rust-lang/crates.io-index\"
checksum = \"0000000000000000000000000000000000000000000000000000000000000000\"

[[package]]
name = \"helper\"
version = \"0.1.0\"
";
    let lock = crate::must_ok(Lock::read(lock_text.as_bytes(), a()), "lock");
    let app_id = crate::must_some(lock.named("app").next(), "app");
    let foo1_id = crate::must_some(lock.entry("foo 1.0.0"), "foo 1.0.0");
    let foo2_id = crate::must_some(lock.entry("foo 2.0.0"), "foo 2.0.0");
    let helper_id = crate::must_some(lock.named("helper").next(), "helper");

    let empty_pkg = |name: &str, deps: Vs<Dep<'static>>| -> Package<'static> {
        Package {
            name: t(name),
            edition: PackageEdition { syntax: Edition::Edition2021, blaze: None },
            lib: Some(Lib { crate_name: t(name), root: t("src/lib.rs"), proc_macro: false }),
            bins: scratch(a()),
            extras: scratch(a()),
            build: None,
            links: None,
            features: scratch(a()),
            deps,
            meta: crate::PackageMeta::unstated(a()),
            patched_from: scratch(a()),
        }
    };
    let make_dep = |key: &str, pkg: &str, kind: DepKind, source: DepSource<'static>| Dep {
        key: t(key),
        package: t(pkg),
        kind,
        platform: None,
        optional: false,
        default_features: true,
        features: scratch(a()),
        source,
        artifact: None,
    };

    let app_pkg = empty_pkg(
        "app",
        fixture([
            make_dep("foo", "foo", DepKind::Normal, DepSource::Registry { req: Some(t("1.0")) }),
            make_dep("foo2", "foo", DepKind::Normal, DepSource::Registry { req: Some(t("2.0")) }),
        ]),
    );
    let foo1_pkg = empty_pkg(
        "foo",
        fixture([
            make_dep("helper", "helper", DepKind::Normal, DepSource::Path),
            // Not in Cargo.lock: must be ignored because foo 1.0.0 is NOT a workspace member.
            make_dep("missing_dev", "missing_dev", DepKind::Dev, DepSource::Registry { req: Some(t("1.0")) }),
        ]),
    );
    let foo2_pkg = empty_pkg("foo", scratch(a()));
    let helper_pkg = empty_pkg("helper", scratch(a()));

    let mut roots = scratch(a());
    roots.push(app_id);
    let ask = Ask { roots, features: scratch(a()), all_features: false, no_default_features: false, tests: true };
    let target = mac();
    let mut res = Resolution::new(&lock, &target, &target, &ask, Resolver::V2, a());
    crate::must_ok(res.member(app_id, app_pkg.clone()), "member app");
    crate::must_ok(res.package(foo1_id, Some(foo1_pkg)), "patched foo 1.0.0");
    crate::must_ok(res.package(helper_id, Some(helper_pkg)), "transitive path helper");
    let needed = match crate::must_ok(res.pass(), "pass 1") {
        Pass::Need(ids) => ids,
        Pass::Done(_) | Pass::Partial(_) => panic!("expected foo 2.0.0 to be requested"),
    };
    assert_eq!(needed.as_slice(), &[foo2_id], "only unpatched registry foo 2.0.0 should be requested");
    crate::must_ok(res.package(foo2_id, Some(foo2_pkg)), "registry foo 2.0.0");
    let graph = match crate::must_ok(res.pass(), "pass 2") {
        Pass::Done(g) => g,
        Pass::Need(_) | Pass::Partial(_) => panic!("graph should resolve cleanly"),
    };
    let summary: Vs<Txt> = graph.units.iter().map(|u| crate::format_cap(a(), format_args!("{} {} {:?}", u.name.as_str(), u.version.as_str(), u.kind))).collect();
    assert!(summary.iter().any(|s| s == "foo 1.0.0 Lib"), "patched foo 1.0.0 missing: {summary:?}");
    assert!(summary.iter().any(|s| s == "foo 2.0.0 Lib"), "registry foo 2.0.0 missing: {summary:?}");
    assert!(summary.iter().any(|s| s == "helper 0.1.0 Lib"), "transitive helper missing: {summary:?}");
    assert!(!summary.iter().any(|s| s.starts_with("foo 1.0.0 Test")), "patched package must not get a test harness: {summary:?}");

    // CONTROL: without supplying the patched path package, `Pass::Partial` refuses with `foo 1.0.0` missing.
    let mut roots2 = scratch(a());
    roots2.push(app_id);
    let ask2 = Ask { roots: roots2, features: scratch(a()), all_features: false, no_default_features: false, tests: false };
    let mut missing = Resolution::new(&lock, &target, &target, &ask2, Resolver::V2, a());
    crate::must_ok(missing.member(app_id, app_pkg), "member app");
    match crate::must_ok(missing.pass(), "pass missing") {
        Pass::Need(ids) => {
            for id in ids.iter().copied() {
                if id == foo2_id {
                    crate::must_ok(missing.package(id, Some(empty_pkg("foo", scratch(a())))), "foo2");
                } else {
                    crate::must_ok(missing.package(id, None), "unreadable");
                }
            }
        }
        Pass::Partial(_) => {}
        Pass::Done(_) => panic!("should not succeed without patched path package"),
    }
    let partial = match crate::must_ok(missing.pass(), "pass partial") {
        Pass::Partial(p) => p,
        other => panic!("expected Partial, got {}", matches!(other, Pass::Done(_))),
    };
    assert!(partial.missing().contains(&foo1_id), "missing should include foo 1.0.0: {:?}", partial.missing());
}

/// A reached `path` dependency the layout could not read (blaze-manifest `Source::Outside`:
/// crates/blaze-shell's `bgit = { path = "../bgit" }` with the anchor at its own folder) is
/// [`UnitError::PathOutsideAnchor`] on the first pass, naming the package, the key and the path
/// as written; it is never a `Need` for the store, which cannot answer a path entry. Prints
/// the error. CONTROL: the same line once the layout found the package (an anchor above both)
/// and answered it with `Resolution::package` resolves, and a `[target.'cfg(windows)']` line of
/// the same kind on macOS is not reached and refuses nothing.
#[test]
fn a_path_dependency_outside_the_anchor_is_named_when_reached() {
    let lock_text = "\
version = 4

[[package]]
name = \"bgit\"
version = \"0.0.0\"

[[package]]
name = \"shell\"
version = \"0.0.0\"
dependencies = [
 \"bgit\",
 \"winonly\",
]

[[package]]
name = \"winonly\"
version = \"0.0.0\"
";
    let lock = crate::must_ok(Lock::read(lock_text.as_bytes(), a()), "lock");
    let shell_id = crate::must_some(lock.named("shell").next(), "shell");
    let bgit_id = crate::must_some(lock.named("bgit").next(), "bgit");
    let pkg = |name: &str, deps: Vs<Dep<'static>>| -> Package<'static> {
        Package {
            name: t(name),
            edition: PackageEdition { syntax: Edition::Edition2021, blaze: None },
            lib: Some(Lib { crate_name: t(name), root: t("src/lib.rs"), proc_macro: false }),
            bins: scratch(a()),
            extras: scratch(a()),
            build: None,
            links: None,
            features: scratch(a()),
            deps,
            meta: crate::PackageMeta::unstated(a()),
            patched_from: scratch(a()),
        }
    };
    let line =|key: &str, platform: Option<&str>, source: DepSource<'static>| Dep {
        key: t(key),
        package: t(key),
        kind: DepKind::Normal,
        platform: platform.map(|p| Platform::parse(p, a())),
        optional: false,
        default_features: true,
        features: scratch(a()),
        source,
        artifact: None,
    };
    let shell = |bgit: DepSource<'static>| {
        pkg(
            "shell",
            fixture([line("bgit", None, bgit), line("winonly", Some("cfg(windows)"), DepSource::OutsideAnchor { path: t("../winonly") })]),
        )
    };
    let target = mac();
    let ask = || {
        let mut roots = scratch(a());
        roots.push(shell_id);
        Ask { roots, features: scratch(a()), all_features: false, no_default_features: false, tests: false }
    };

    let asked = ask();
    let mut res = Resolution::new(&lock, &target, &target, &asked, Resolver::V2, a());
    crate::must_ok(res.member(shell_id, shell(DepSource::OutsideAnchor { path: t("../bgit") })), "member shell");
    let error = match res.pass() {
        Err(error) => error,
        Ok(Pass::Need(ids)) => panic!("asked the store for {} package(s): a path entry it cannot answer", ids.len()),
        Ok(Pass::Done(_) | Pass::Partial(_)) => panic!("a graph without the unread path package"),
    };
    match &error {
        UnitError::PathOutsideAnchor { package, dep, path } => {
            assert_eq!((package.as_str(), dep.as_str(), path.as_str()), ("shell", "bgit", "../bgit"));
        }
        other => panic!("expected PathOutsideAnchor, got {other}"),
    }

    // CONTROL: the layout found bgit (Source::Path) and answered it.
    let asked = ask();
    let mut res = Resolution::new(&lock, &target, &target, &asked, Resolver::V2, a());
    crate::must_ok(res.member(shell_id, shell(DepSource::Path)), "member shell");
    crate::must_ok(res.package(bgit_id, Some(pkg("bgit", scratch(a())))), "path package bgit");
    let graph = match crate::must_ok(res.pass(), "pass") {
        Pass::Done(graph) => graph,
        Pass::Need(ids) => panic!("asked for {} package(s) with every reached package answered", ids.len()),
        Pass::Partial(_) => panic!("partial with every reached package answered"),
    };
    let names: Vs<&str> = graph.units.iter().map(|u| u.name.as_str()).collect();
    assert!(names.as_slice().contains(&"bgit"), "bgit is a unit: {names:?}");
    assert!(!names.as_slice().contains(&"winonly"), "a cfg(windows) line was reached on macOS: {names:?}");
}

#[test]
fn outside_patch_refuses_when_unanswered_and_resolves_when_answered_and_registry_cannot_escape() {
    use crate::input::OutsidePatch;

    const LOCK: &str = r#"version = 4

[[package]]
name = "app"
version = "0.1.0"
dependencies = [
 "cfg-if",
 "inner",
 "remote",
]

[[package]]
name = "cfg-if"
version = "1.0.4"

[[package]]
name = "inner"
version = "0.1.0"

[[package]]
name = "remote"
version = "1.0.0"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
dependencies = [
 "inner",
]
"#;
    let lock = crate::must_ok(Lock::read(LOCK.as_bytes(), a()), "lock");
    let app_id = crate::must_some(lock.named("app").next(), "app");
    let cfg_if_id = crate::must_some(lock.named("cfg-if").next(), "cfg-if");
    let inner_id = crate::must_some(lock.named("inner").next(), "inner");
    let remote_id = crate::must_some(lock.named("remote").next(), "remote");
    let make_pkg = |name: &str, deps: Vs<Dep<'static>>| Package {
        name: t(name),
        edition: PackageEdition { syntax: Edition::Edition2021, blaze: None },
        lib: Some(Lib { crate_name: t(name), root: t("src/lib.rs"), proc_macro: false }),
        bins: scratch(a()),
        extras: scratch(a()),
        build: None,
        links: None,
        features: scratch(a()),
        deps,
        meta: crate::PackageMeta::unstated(a()),
        patched_from: scratch(a()),
    };
    let dep_line = |key: &str, source: DepSource<'static>| Dep {
        key: t(key),
        package: t(key),
        kind: DepKind::Normal,
        platform: None,
        optional: false,
        default_features: true,
        features: scratch(a()),
        source,
        artifact: None,
    };
    let target = mac();
    let ask = || {
        let mut roots = scratch(a());
        roots.push(app_id);
        Ask { roots, features: scratch(a()), all_features: false, no_default_features: false, tests: false }
    };

    // 1. Unanswered `[patch.crates-io]` outside anchor refuses with `UnitError::PathOutsideAnchor`
    //    naming `[patch.crates-io]`, package, and path (never falling through to `StoreSources`).
    let asked = ask();
    let mut res = Resolution::new(&lock, &target, &target, &asked, Resolver::V2, a());
    res.outside_patch(OutsidePatch { source: t("crates-io"), package: t("cfg-if"), path: t("../vendor/cfg-if") });
    crate::must_ok(
        res.member(
            app_id,
            make_pkg(
                "app",
                fixture([
                    dep_line("cfg-if", DepSource::Registry { req: Some(t("1")) }),
                    dep_line("inner", DepSource::OutsideAnchor { path: t("../../../libs/inner") }),
                    dep_line("remote", DepSource::Registry { req: Some(t("1")) }),
                ]),
            ),
        ),
        "app",
    );
    crate::must_ok(res.package(inner_id, Some(make_pkg("inner", scratch(a())))), "inner");
    crate::must_ok(res.package(remote_id, Some(make_pkg("remote", scratch(a())))), "remote");
    match res.pass() {
        Err(UnitError::PathOutsideAnchor { package, dep, path }) => {
            assert_eq!((package.as_str(), dep.as_str(), path.as_str()), ("[patch.crates-io]", "cfg-if", "../vendor/cfg-if"));
        }
        Err(other) => panic!("expected PathOutsideAnchor for outside [patch.crates-io], got {other}"),
        Ok(Pass::Need(ids)) => panic!("expected PathOutsideAnchor, got Need({} ids)", ids.len()),
        Ok(Pass::Done(_) | Pass::Partial(_)) => panic!("expected PathOutsideAnchor, got Done/Partial"),
    }

    // 2. Local package with answered `DepSource::OutsideAnchor` (`../../../libs/inner`) AND
    //    answered `[patch.crates-io]` (`cfg-if`) resolves cleanly!
    crate::must_ok(res.package(cfg_if_id, Some(make_pkg("cfg-if", scratch(a())))), "cfg-if");
    let graph = match crate::must_ok(res.pass(), "pass with answered external path packages") {
        Pass::Done(graph) => graph,
        Pass::Need(ids) => panic!("unexpected Need: {ids:?}"),
        Pass::Partial(partial) => panic!("unexpected Partial: {partial:?}"),
    };
    let names: Vs<&str> = graph.units.iter().map(|u| u.name.as_str()).collect();
    assert!(names.as_slice().contains(&"cfg-if"), "cfg-if unit missing: {names:?}");
    assert!(names.as_slice().contains(&"inner"), "inner unit missing: {names:?}");

    // 3. Security invariant: a fetched Registry package with `DepSource::OutsideAnchor` MUST
    //    NEVER resolve to a local `LockSource::Path` package, even when that local package IS
    //    answered in `Resolution`.
    let asked = ask();
    let mut sec = Resolution::new(&lock, &target, &target, &asked, Resolver::V2, a());
    crate::must_ok(
        sec.member(
            app_id,
            make_pkg(
                "app",
                fixture([
                    dep_line("cfg-if", DepSource::Registry { req: Some(t("1")) }),
                    dep_line("inner", DepSource::Path),
                    dep_line("remote", DepSource::Registry { req: Some(t("1")) }),
                ]),
            ),
        ),
        "app",
    );
    crate::must_ok(sec.package(cfg_if_id, Some(make_pkg("cfg-if", scratch(a())))), "cfg-if");
    crate::must_ok(sec.package(inner_id, Some(make_pkg("inner", scratch(a())))), "inner");
    crate::must_ok(
        sec.package(
            remote_id,
            Some(make_pkg("remote", fixture([dep_line("inner", DepSource::OutsideAnchor { path: t("../../../libs/inner") })]))),
        ),
        "remote",
    );
    match sec.pass() {
        Err(UnitError::PathOutsideAnchor { package, dep, path }) => {
            assert_eq!((package.as_str(), dep.as_str(), path.as_str()), ("remote", "inner", "../../../libs/inner"));
        }
        Err(other) => panic!("registry crate must NOT escape its archive via OutsideAnchor, got {other}"),
        Ok(Pass::Need(ids)) => panic!("registry crate must NOT escape its archive, got Need({} ids)", ids.len()),
        Ok(Pass::Done(_) | Pass::Partial(_)) => panic!("registry crate must NOT escape its archive, got Done/Partial"),
    }
}

#[test]
fn disambiguates_same_name_git_deps_patched_to_different_paths() {
    const LOCK: &str = r#"version = 4

[[package]]
name = "app"
version = "0.1.0"
dependencies = [
 "foo 1.0.0",
 "foo 2.0.0",
]

[[package]]
name = "foo"
version = "1.0.0"

[[package]]
name = "foo"
version = "2.0.0"
"#;
    let lock = crate::must_ok(Lock::read(LOCK.as_bytes(), a()), "lock");
    let app_id = crate::must_some(lock.named("app").next(), "app");
    let foo1_id = crate::must_some(lock.entry("foo 1.0.0"), "foo 1.0.0");
    let foo2_id = crate::must_some(lock.entry("foo 2.0.0"), "foo 2.0.0");

    let make_dep = |key: &str, url: &str| Dep {
        key: t(key),
        package: t("foo"),
        kind: DepKind::Normal,
        platform: None,
        optional: false,
        default_features: true,
        features: scratch(a()),
        source: DepSource::Git { url: t(url) },
        artifact: None,
    };
    let make_pkg = |name: &str, deps: Vs<Dep<'static>>, patched_from: Option<&str>| -> Package<'static> {
        let mut pf = scratch(a());
        if let Some(src) = patched_from {
            pf.push(t(src));
        }
        Package {
            name: t(name),
            edition: PackageEdition { syntax: Edition::Edition2021, blaze: None },
            lib: Some(Lib { crate_name: t(name), root: t("src/lib.rs"), proc_macro: false }),
            bins: scratch(a()),
            extras: scratch(a()),
            build: None,
            links: None,
            features: scratch(a()),
            deps,
            meta: crate::PackageMeta::unstated(a()),
            patched_from: pf,
        }
    };
    let app_pkg = make_pkg(
        "app",
        fixture([
            make_dep("foo_a", "https://example.com/a/foo.git"),
            make_dep("foo_b", "https://example.com/b/foo"),
        ]),
        None,
    );
    let mut foo1_pkg = make_pkg("foo", scratch(a()), Some("https://example.com/a/foo"));
    foo1_pkg.patched_from.push(t("https://example.com/a/foo.git"));
    let foo2_pkg = make_pkg("foo", scratch(a()), Some("https://example.com/b/foo.git"));

    let target = mac();
    let mut roots = scratch(a());
    roots.push(app_id);
    let ask = Ask { roots, features: scratch(a()), all_features: false, no_default_features: false, tests: false };
    let mut res = Resolution::new(&lock, &target, &target, &ask, Resolver::V2, a());
    crate::must_ok(res.member(app_id, app_pkg), "member app");
    assert!(matches!(res.pass(), Err(UnitError::AmbiguousLock { .. })));
    crate::must_ok(res.package(foo1_id, Some(foo1_pkg)), "foo1");
    crate::must_ok(res.package(foo2_id, Some(foo2_pkg)), "foo2");
    let graph = match crate::must_ok(res.pass(), "resolve patched same-name git deps") {
        Pass::Done(g) => g,
        Pass::Need(_) | Pass::Partial(_) => panic!("expected clean resolution"),
    };
    let app_unit = crate::must_some(graph.units.iter().find(|u| u.name.as_str() == "app"), "app unit");
    let dep_a = crate::must_some(app_unit.deps.iter().find(|d| d.name.as_str() == "foo_a"), "foo_a dep");
    let dep_b = crate::must_some(app_unit.deps.iter().find(|d| d.name.as_str() == "foo_b"), "foo_b dep");
    assert_eq!(graph.units[dep_a.unit.index()].version.as_str(), "1.0.0");
    assert_eq!(graph.units[dep_b.unit.index()].version.as_str(), "2.0.0");
    crate::must_ok(res.package(foo1_id, None), "withdraw first patch");
    assert!(matches!(res.pass(), Err(UnitError::AmbiguousLock { .. })));
}

/// Zero-alloc `record::encode` cfg verification accepts valid units (lib, test, proc_macro,
/// panic=unwind override) and rejects extra, missing, or unsorted cfg atoms with `NotItsCfg`.
#[test]
fn record_encode_cfg_is_accepts_valid_and_rejects_mutated() {
    let ps = [
        pkg("app").member().feature("f1", &[]).dep(dep("pm")),
        pkg("pm").proc_macro(),
    ];
    let target = mac();
    let host = mac();
    let mut ask = Ask {
        roots: scratch(a()),
        features: scratch(a()),
        all_features: false,
        no_default_features: false,
        tests: true,
    };
    let lock = crate::must_ok(fixture_lock(&ps), "lock");
    ask.roots.push(LockId(0));
    ask.features.push(t("f1"));
    let mut res = Resolution::new(&lock, &target, &host, &ask, Resolver::V2, a());
    crate::must_ok(res.member(LockId(0), ps[0].facts()), "member app");
    crate::must_ok(res.package(LockId(1), Some(ps[1].facts())), "pkg pm");
    let mut graph = match crate::must_ok(res.pass(), "resolve") {
        Pass::Done(g) => g,
        Pass::Need(_) | Pass::Partial(_) => panic!("expected Done"),
    };
    let encoded = crate::must_ok(record::encode(&graph, &target, &host, a()), "valid cfg encodes");
    let decoded = crate::must_ok(record::decode(encoded.as_slice(), a()), "valid record decodes");
    let re_encoded = crate::must_ok(record::encode(&decoded.graph, &target, &host, a()), "re-encodes");
    assert_eq!(re_encoded.as_slice(), encoded.as_slice());

    // Extra cfg atom is rejected.
    let saved = graph.units[0].cfg.clone();
    graph.units[0].cfg.push(CfgAtom::flag("zzz_bogus_extra", a()));
    assert!(record::encode(&graph, &target, &host, a()).is_err(), "extra cfg atom rejected");
    graph.units[0].cfg = saved.clone();

    // Missing cfg atom is rejected.
    assert!(graph.units[0].cfg.values_mut().pop().is_some());
    assert!(record::encode(&graph, &target, &host, a()).is_err(), "missing cfg atom rejected");
    graph.units[0].cfg = saved;
}

/// Blocker C4 regression: `Resolution::for_host_units` resolves a `BuildScript` against
/// `wasm32-wasip1` rather than host Linux, activating `[target.'cfg(target_os = "wasi")'.dependencies]`
/// (including renamed deps `libc_errno = { package = "errno" }`, weak dep features `libc?/std` and
/// `libc_errno?/std`, and newly-included dep build scripts like `libc/build.rs`), while excluding
/// Linux-only deps (`linux-raw-sys`) and normal `[dependencies]` of the root package.
#[test]
fn host_units_resolves_target_specific_renamed_deps_weak_features_and_dep_build_scripts() {
    let linux_desc = {
        TargetDesc::new("x86_64-unknown-linux-gnu", [CfgAtom::flag("unix", a()), CfgAtom::pair("target_os", "linux", a()), CfgAtom::pair("target_arch", "x86_64", a())], a())
    };
    let wasi_desc = {
        TargetDesc::new("wasm32-wasip1", [CfgAtom::pair("target_family", "wasm", a()), CfgAtom::pair("target_os", "wasi", a()), CfgAtom::pair("target_env", "p1", a()), CfgAtom::pair("target_arch", "wasm32", a())], a())
    };

    let ps = [
        // 0: app (has normal dep `normal_only` and build-dep `rustix_like`)
        pkg("app")
            .member()
            .build()
            .dep(dep("normal_only"))
            .dep(dep("rustix_like").build()),
        // 1: normal_only (must NEVER be pulled into app's BuildScript host-unit resolution)
        pkg("normal_only"),
        // 2: rustix_like (on Linux: bitflags + linux_raw_sys, optional libc/libc_errno;
        //    on WASI: bitflags + non-optional libc + renamed libc_errno -> errno; weak std features)
        pkg("rustix_like")
            .build()
            .feature("default", &["std"])
            .feature("std", &["bitflags/std", "libc?/std", "libc_errno?/std"])
            .dep(dep("bitflags").no_default())
            .dep(dep("linux_raw_sys").on("cfg(target_os = \"linux\")"))
            .dep(dep("libc").on("cfg(target_os = \"linux\")").optional().no_default())
            .dep(dep("libc_errno").package("errno").on("cfg(target_os = \"linux\")").optional().no_default())
            .dep(dep("libc").on("cfg(target_os = \"wasi\")").no_default())
            .dep(dep("libc_errno").package("errno").on("cfg(target_os = \"wasi\")").no_default()),
        // 3: bitflags
        pkg("bitflags").feature("std", &[]),
        // 4: linux_raw_sys
        pkg("linux_raw_sys"),
        // 5: libc (has its own build.rs and `std` feature!)
        pkg("libc").build().feature("default", &["std"]).feature("std", &[]),
        // 6: errno (depends on libc on WASI, std enables libc/std)
        pkg("errno")
            .feature("default", &["std"])
            .feature("std", &["libc/std"])
            .dep(dep("libc").on("cfg(target_os = \"wasi\")").no_default()),
    ];
    let lock = crate::must_ok(fixture_lock(&ps), "lock");

    // 1. Host Linux UnitGraph has ONLY bitflags + linux_raw_sys under rustix_like (NO libc, NO errno).
    let mut ask_roots = scratch(a());
    ask_roots.push(LockId(0));
    let ask = Ask { roots: ask_roots, features: scratch(a()), all_features: false, no_default_features: false, tests: false };
    let mut host_res = Resolution::new(&lock, &linux_desc, &linux_desc, &ask, Resolver::V2, a());
    crate::must_ok(host_res.member(LockId(0), ps[0].facts()), "app");
    for i in 1..ps.len() {
        crate::must_ok(host_res.package(LockId(crate::must_ok(u32::try_from(i), "package index fits in u32")), Some(ps[i].facts())), "pkg");
    }
    let host_graph = match crate::must_ok(host_res.pass(), "host pass") {
        Pass::Done(g) => g,
        Pass::Need(_) | Pass::Partial(_) => panic!("expected Done on host"),
    };
    let host_rustix = crate::must_some(
        host_graph
            .units
            .iter()
            .find(|u| u.name.as_str() == "rustix_like" && u.kind == UnitKind::Lib),
        "host rustix_like",
    );
    let host_dep_names: Vs<_> = host_rustix.deps.iter().map(|d| d.name.as_str()).collect();
    assert_eq!(host_dep_names.as_slice(), ["bitflags", "linux_raw_sys"]);
    assert!(!host_graph.units.iter().any(|u| u.name.as_str() == "errno" || u.name.as_str() == "libc"));

    // 2. Host-unit resolution for `wasm32-wasip1` resolves rustix_like -> (bitflags, libc, libc_errno -> errno),
    //    propagates `std` via `libc?/std` and `libc_errno?/std`, includes `libc`'s BuildScript,
    //    and omits `linux_raw_sys` and `normal_only`.
    let mut wasm_roots = scratch(a());
    wasm_roots.push(HostUnitAsk { package: LockId(0), kind: HostUnitKind::BuildScript, side: HostFeatureSide::Target, features: scratch(a()) });
    let mut wasm_res = Resolution::for_host_units(&lock, &wasi_desc, wasm_roots, Resolver::V2, a());
    crate::must_ok(host_res.move_packages_into(&mut wasm_res), "move packages");
    let wasm_graph = match crate::must_ok(wasm_res.pass(), "wasi pass") {
        Pass::Done(g) => g,
        Pass::Need(_) | Pass::Partial(_) => panic!("expected Done on wasi"),
    };

    assert!(!wasm_graph.units.iter().any(|u| u.name.as_str() == "normal_only"), "BuildScript must not pull in normal deps");
    assert!(!wasm_graph.units.iter().any(|u| u.name.as_str() == "linux_raw_sys"), "wasi must not pull in Linux-only deps");

    let wasm_rustix = crate::must_some(
        wasm_graph
            .units
            .iter()
            .find(|u| u.name.as_str() == "rustix_like" && u.kind == UnitKind::Lib),
        "wasm rustix_like",
    );
    let wasm_dep_names: Vs<_> = wasm_rustix.deps.iter().map(|d| d.name.as_str()).collect();
    assert_eq!(wasm_dep_names.as_slice(), ["bitflags", "libc", "libc_errno"]);
    assert!(wasm_rustix.build_script.is_some(), "rustix_like build script kept");

    let libc_dep = crate::must_some(wasm_rustix.deps.iter().find(|d| d.name.as_str() == "libc"), "libc dep");
    let libc_unit = &wasm_graph.units[libc_dep.unit.index()];
    assert_eq!(libc_unit.name.as_str(), "libc");
    assert!(libc_unit.features.iter().map(|f| f.as_str()).eq(["std"]));
    let libc_bs = crate::must_some(libc_unit.build_script, "libc must have its own build_script unit");
    assert_eq!(wasm_graph.units[libc_bs.index()].kind, UnitKind::BuildScript);
    assert_eq!(wasm_graph.units[libc_bs.index()].name.as_str(), "libc");

    let errno_dep = crate::must_some(wasm_rustix.deps.iter().find(|d| d.name.as_str() == "libc_errno"), "renamed libc_errno dep");
    let errno_unit = &wasm_graph.units[errno_dep.unit.index()];
    assert_eq!(errno_unit.name.as_str(), "errno");
    assert!(errno_unit.features.iter().map(|f| f.as_str()).eq(["std"]));
    let errno_deps: Vs<_> = errno_unit.deps.iter().map(|d| d.name.as_str()).collect();
    assert_eq!(errno_deps.as_slice(), ["libc"]);
}

/// Under resolver 2/3, a package built for BOTH target (feature `feat_a`) and host (feature
/// `feat_b`) has two distinct `BuildScript` units with separate feature namespaces.
/// `Resolution::for_host_units` must preserve `HostFeatureSide::Target` vs `HostFeatureSide::Host`
/// so `feat_a` and `feat_b` never bleed into each other.
#[test]
fn host_units_preserves_target_and_host_build_script_feature_namespaces_distinct() {
    let linux_desc = {
        TargetDesc::new("x86_64-unknown-linux-gnu", [CfgAtom::pair("target_os", "linux", a())], a())
    };
    let wasi_desc = {
        TargetDesc::new("wasm32-wasip1", [CfgAtom::pair("target_os", "wasi", a())], a())
    };

    let ps = [
        // 0: app depends on `shared` normally with `feat_a` AND as a build-dep with `feat_b`.
        pkg("app")
            .member()
            .build()
            .dep(dep("shared").no_default().features(&["feat_a"]))
            .dep(dep("shared").build().no_default().features(&["feat_b"])),
        // 1: shared has its own build.rs and two disjoint features.
        pkg("shared").build().feature("feat_a", &[]).feature("feat_b", &[]),
    ];
    let lock = crate::must_ok(fixture_lock(&ps), "lock");

    let mut ask_roots = scratch(a());
    ask_roots.push(LockId(0));
    let ask = Ask { roots: ask_roots, features: scratch(a()), all_features: false, no_default_features: false, tests: false };
    let mut host_res = Resolution::new(&lock, &linux_desc, &linux_desc, &ask, Resolver::V2, a());
    crate::must_ok(host_res.member(LockId(0), ps[0].facts()), "app");
    crate::must_ok(host_res.package(LockId(1), Some(ps[1].facts())), "shared");
    let host_graph = match crate::must_ok(host_res.pass(), "host pass") {
        Pass::Done(g) => g,
        Pass::Need(_) | Pass::Partial(_) => panic!("expected Done on host"),
    };

    // Host graph must have two distinct BuildScript units for `shared`: Target(`feat_a`) and Host(`feat_b`).
    let mut wasm_roots = scratch(a());
    for (idx, unit) in host_graph.units.iter().enumerate() {
        let kind = match unit.kind {
            UnitKind::BuildScript => HostUnitKind::BuildScript,
            UnitKind::ProcMacro => HostUnitKind::ProcMacro,
            UnitKind::Lib | UnitKind::Bin(_) | UnitKind::Test { .. } | UnitKind::IntegrationTest(_) | UnitKind::Example(_) | UnitKind::Bench(_) => continue,
        };
        let features = unit.features.iter().cloned().collect();
        wasm_roots.push(HostUnitAsk {
            package: unit.package,
            kind,
            side: host_graph.host_unit_side(UnitId(crate::must_ok(u32::try_from(idx), "unit index fits in u32"))),
            features,
        });
    }
    let shared_asks = wasm_roots.iter().filter(|r| r.package == LockId(1)).count();
    assert_eq!(shared_asks, 2, "host graph must produce 2 distinct BuildScript units for shared");

    let mut wasm_res = Resolution::for_host_units(&lock, &wasi_desc, wasm_roots, Resolver::V2, a());
    crate::must_ok(host_res.move_packages_into(&mut wasm_res), "move packages");
    let wasm_graph = match crate::must_ok(wasm_res.pass(), "wasi pass") {
        Pass::Done(g) => g,
        Pass::Need(_) | Pass::Partial(_) => panic!("expected Done on wasi"),
    };

    let mut shared_bs_feats = scratch(a());
    for u in wasm_graph.units.iter().filter(|u| u.name.as_str() == "shared" && u.kind == UnitKind::BuildScript) {
        let fs: Vs<_> = u.features.iter().map(|f| f.as_str()).collect();
        shared_bs_feats.push(fs);
    }
    shared_bs_feats.as_mut_slice().sort_unstable_by(|x, y| x.as_slice().cmp(y.as_slice()));
    assert_eq!(shared_bs_feats.len(), 2);
    assert_eq!(shared_bs_feats[0].as_slice(), ["feat_a"]);
    assert_eq!(shared_bs_feats[1].as_slice(), ["feat_b"]);
}

/// Under resolver 1, target-specific dependency feature requests unify across all targets (even
/// inactive ones): if `app` requests build-dep `shared` with `feat_a` under `cfg(target_os =
/// "linux")` and `feat_b` under `cfg(target_os = "wasi")`, `Resolution::for_host_units` on WASI
/// must keep the unified `["feat_a", "feat_b"]` while omitting inactive Linux-only edges from `deps`.
#[test]
fn host_units_resolver_v1_unifies_features_from_inactive_linux_and_active_wasi_build_deps() {
    let wasi_desc = {
        TargetDesc::new("wasm32-wasip1", [CfgAtom::pair("target_os", "wasi", a())], a())
    };

    let ps = [
        // 0: app has normal dep `normal_only` (must NOT be walked) and two platform-specific build-deps.
        pkg("app")
            .member()
            .build()
            .dep(dep("normal_only"))
            .dep(dep("shared").build().on("cfg(target_os = \"linux\")").no_default().features(&["feat_a"]))
            .dep(dep("shared").build().on("cfg(target_os = \"wasi\")").no_default().features(&["feat_b"]))
            .dep(dep("linux_only").build().on("cfg(target_os = \"linux\")")),
        // 1: normal_only
        pkg("normal_only"),
        // 2: shared
        pkg("shared").feature("feat_a", &[]).feature("feat_b", &[]),
        // 3: linux_only (not active on WASI; must NOT appear in emitted WASI units)
        pkg("linux_only"),
    ];
    let lock = crate::must_ok(fixture_lock(&ps), "lock");

    let mut wasm_roots = scratch(a());
    wasm_roots.push(HostUnitAsk {
        package: LockId(0),
        kind: HostUnitKind::BuildScript,
        side: HostFeatureSide::Target,
        features: scratch(a()),
    });
    let mut wasm_res = Resolution::for_host_units(&lock, &wasi_desc, wasm_roots, Resolver::V1, a());
    crate::must_ok(wasm_res.member(LockId(0), ps[0].facts()), "app");
    for i in 1..ps.len() {
        crate::must_ok(wasm_res.package(LockId(crate::must_ok(u32::try_from(i), "package index fits in u32")), Some(ps[i].facts())), "pkg");
    }
    let wasm_graph = match crate::must_ok(wasm_res.pass(), "wasi resolver 1 pass") {
        Pass::Done(g) => g,
        Pass::Need(_) | Pass::Partial(_) => panic!("expected Done"),
    };

    assert!(!wasm_graph.units.iter().any(|u| u.name.as_str() == "normal_only"), "BuildScript must not walk normal deps");
    assert!(!wasm_graph.units.iter().any(|u| u.name.as_str() == "linux_only"), "inactive Linux-only dep must not emit a WASI unit");
    let shared_unit = crate::must_some(
        wasm_graph
            .units
            .iter()
            .find(|u| u.name.as_str() == "shared" && u.kind == UnitKind::Lib),
        "shared lib unit",
    );
    let mut feats: Vs<_> = shared_unit.features.iter().map(|f| f.as_str()).collect();
    feats.as_mut_slice().sort_unstable();
    assert_eq!(feats.as_slice(), ["feat_a", "feat_b"], "resolver 1 must unify inactive Linux `feat_a` with active WASI `feat_b`");
}

/// Regression for Wave 14 PR 3 (`libc 0.2.191` cross-platform failure): a package (`libc`) reached on the
/// host graph ONLY through a `cfg(unix)` proc-macro dependency has a `Host`-side `BuildScript`
/// (`features = ["default", "std"]`). Under `wasm32-wasip1` (`cfg(unix)` is false), no
/// server unit points `server.build_script = Some(libc_bs)` (`saw_server == false`).
/// Storing `feature_side: HostFeatureSide` explicitly on `Unit` (and persisting it in `BUG5`
/// records) must keep `host_unit_side` returning `HostFeatureSide::Host` both before and after
/// `record::encode`/`record::decode`.
#[test]
fn host_only_build_script_preserves_host_feature_side_without_server_and_across_record() {
    let linux_desc = {
        TargetDesc::new("x86_64-unknown-linux-gnu", [CfgAtom::flag("unix", a()), CfgAtom::pair("target_os", "linux", a())], a())
    };
    let wasi_desc = {
        TargetDesc::new("wasm32-wasip1", [CfgAtom::pair("target_os", "wasi", a())], a())
    };

    let ps = [
        // 0: app depends on proc-macro `pm`
        pkg("app").member().dep(dep("pm")),
        // 1: pm depends on `libc` ONLY under `cfg(unix)` (with default+std features)
        pkg("pm").proc_macro().dep(dep("libc").on("cfg(unix)")),
        // 2: libc has build.rs and default -> std
        pkg("libc").build().feature("default", &["std"]).feature("std", &[]),
    ];
    let lock = crate::must_ok(fixture_lock(&ps), "lock");

    let mut ask_roots = scratch(a());
    ask_roots.push(LockId(0));
    let ask = Ask { roots: ask_roots, features: scratch(a()), all_features: false, no_default_features: false, tests: false };
    let mut host_res = Resolution::new(&lock, &linux_desc, &linux_desc, &ask, Resolver::V2, a());
    crate::must_ok(host_res.member(LockId(0), ps[0].facts()), "app");
    for i in 1..ps.len() {
        crate::must_ok(host_res.package(LockId(crate::must_ok(u32::try_from(i), "package index fits in u32")), Some(ps[i].facts())), "pkg");
    }
    let host_graph = match crate::must_ok(host_res.pass(), "host pass") {
        Pass::Done(g) => g,
        Pass::Need(_) | Pass::Partial(_) => panic!("expected Done on host"),
    };

    let (host_libc_idx, host_libc_bs) = crate::must_some(
        host_graph
            .units
            .iter()
            .enumerate()
            .find(|(_, u)| u.name.as_str() == "libc" && u.kind == UnitKind::BuildScript),
        "host libc build script",
    );
    assert_eq!(host_libc_bs.feature_side, HostFeatureSide::Host);
    assert_eq!(host_graph.host_unit_side(UnitId(crate::must_ok(u32::try_from(host_libc_idx), "unit index fits in u32"))), HostFeatureSide::Host);
    assert!(host_libc_bs.features.iter().map(|f| f.as_str()).eq(["default", "std"]));

    // Seed cross-platform host-unit resolution from all BuildScript/ProcMacro units of host_graph.
    let mut wasm_roots = scratch(a());
    for (idx, unit) in host_graph.units.iter().enumerate() {
        let kind = match unit.kind {
            UnitKind::BuildScript => HostUnitKind::BuildScript,
            UnitKind::ProcMacro => HostUnitKind::ProcMacro,
            UnitKind::Lib | UnitKind::Bin(_) | UnitKind::Test { .. } | UnitKind::IntegrationTest(_) | UnitKind::Example(_) | UnitKind::Bench(_) => continue,
        };
        let features = unit.features.iter().cloned().collect();
        wasm_roots.push(HostUnitAsk {
            package: unit.package,
            kind,
            side: host_graph.host_unit_side(UnitId(crate::must_ok(u32::try_from(idx), "unit index fits in u32"))),
            features,
        });
    }
    let mut wasm_res = Resolution::for_host_units(&lock, &wasi_desc, wasm_roots, Resolver::V2, a());
    crate::must_ok(host_res.move_packages_into(&mut wasm_res), "move packages");
    let wasm_graph = match crate::must_ok(wasm_res.pass(), "wasi pass") {
        Pass::Done(g) => g,
        Pass::Need(_) | Pass::Partial(_) => panic!("expected Done on wasi"),
    };

    // On WASI (`cfg(unix)` false), `libc` has NO Lib server unit (`saw_server == false`).
    assert!(
        !wasm_graph.units.iter().any(|u| u.name.as_str() == "libc" && u.kind == UnitKind::Lib),
        "cfg(unix) is false on WASI so libc has no Lib server unit"
    );
    let (wasm_libc_idx, wasm_libc_bs) = crate::must_some(
        wasm_graph
            .units
            .iter()
            .enumerate()
            .find(|(_, u)| u.name.as_str() == "libc" && u.kind == UnitKind::BuildScript),
        "wasi libc build script",
    );
    assert_eq!(wasm_libc_bs.feature_side, HostFeatureSide::Host);
    assert_eq!(wasm_graph.host_unit_side(UnitId(crate::must_ok(u32::try_from(wasm_libc_idx), "unit index fits in u32"))), HostFeatureSide::Host);
    assert!(wasm_libc_bs.features.iter().map(|f| f.as_str()).eq(["default", "std"]));

    // Encode/decode round-trip must preserve `feature_side == HostFeatureSide::Host` even with no server.
    let encoded = crate::must_ok(record::encode(&wasm_graph, &wasi_desc, &wasi_desc, a()), "encode wasm graph");
    let decoded = crate::must_ok(record::decode(encoded.as_slice(), a()), "decode wasm graph");
    let decoded_bs = &decoded.graph.units[wasm_libc_idx];
    assert_eq!(decoded_bs.feature_side, HostFeatureSide::Host);
    assert_eq!(decoded.graph.host_unit_side(UnitId(crate::must_ok(u32::try_from(wasm_libc_idx), "unit index fits in u32"))), HostFeatureSide::Host);
    assert_eq!(
        crate::must_ok(record::encode(&decoded.graph, &decoded.target, &decoded.host, a()), "re-encode").as_slice(),
        encoded.as_slice()
    );
}

/// Dual-side build script with identical features on BOTH `Target` and `Host` sides, where NEITHER
/// side has a server unit in the secondary graph: both units must remain distinct,
/// keep their exact `HostFeatureSide`, and survive `record::encode`/`record::decode`.
#[test]
fn dual_side_same_feature_build_scripts_stay_distinct_without_servers() {
    let linux_desc = {
        TargetDesc::new("x86_64-unknown-linux-gnu", [CfgAtom::flag("unix", a()), CfgAtom::pair("target_os", "linux", a())], a())
    };
    let wasi_desc = {
        TargetDesc::new("wasm32-wasip1", [CfgAtom::pair("target_os", "wasi", a())], a())
    };

    let ps = [
        // 0: app depends on `libc` (Target) and `pm` (ProcMacro)
        pkg("app").member().dep(dep("libc")).dep(dep("pm")),
        // 1: pm depends on `libc` ONLY under `cfg(unix)` (Host) with the exact same default+std features
        pkg("pm").proc_macro().dep(dep("libc").on("cfg(unix)")),
        // 2: libc has build.rs and default -> std
        pkg("libc").build().feature("default", &["std"]).feature("std", &[]),
    ];
    let lock = crate::must_ok(fixture_lock(&ps), "lock");

    let mut ask_roots = scratch(a());
    ask_roots.push(LockId(0));
    let ask = Ask { roots: ask_roots, features: scratch(a()), all_features: false, no_default_features: false, tests: false };
    let mut host_res = Resolution::new(&lock, &linux_desc, &linux_desc, &ask, Resolver::V2, a());
    crate::must_ok(host_res.member(LockId(0), ps[0].facts()), "app");
    for i in 1..ps.len() {
        crate::must_ok(host_res.package(LockId(crate::must_ok(u32::try_from(i), "package index fits in u32")), Some(ps[i].facts())), "pkg");
    }
    let host_graph = match crate::must_ok(host_res.pass(), "host pass") {
        Pass::Done(g) => g,
        Pass::Need(_) | Pass::Partial(_) => panic!("expected Done on host"),
    };

    let mut wasm_roots = scratch(a());
    for (idx, unit) in host_graph.units.iter().enumerate() {
        let kind = match unit.kind {
            UnitKind::BuildScript => HostUnitKind::BuildScript,
            UnitKind::ProcMacro => HostUnitKind::ProcMacro,
            UnitKind::Lib | UnitKind::Bin(_) | UnitKind::Test { .. } | UnitKind::IntegrationTest(_) | UnitKind::Example(_) | UnitKind::Bench(_) => continue,
        };
        let features = unit.features.iter().cloned().collect();
        wasm_roots.push(HostUnitAsk {
            package: unit.package,
            kind,
            side: host_graph.host_unit_side(UnitId(crate::must_ok(u32::try_from(idx), "unit index fits in u32"))),
            features,
        });
    }
    let mut wasm_res = Resolution::for_host_units(&lock, &wasi_desc, wasm_roots, Resolver::V2, a());
    crate::must_ok(host_res.move_packages_into(&mut wasm_res), "move packages");
    let wasm_graph = match crate::must_ok(wasm_res.pass(), "wasi pass") {
        Pass::Done(g) => g,
        Pass::Need(_) | Pass::Partial(_) => panic!("expected Done on wasi"),
    };

    let encoded = crate::must_ok(record::encode(&wasm_graph, &wasi_desc, &wasi_desc, a()), "encode wasm graph");
    let decoded = crate::must_ok(record::decode(encoded.as_slice(), a()), "decode wasm graph");

    for graph in [&wasm_graph, &decoded.graph] {
        assert!(!graph.units.iter().any(|u| u.name.as_str() == "libc" && u.kind == UnitKind::Lib));
        let mut sides = scratch(a());
        for (idx, u) in graph.units.iter().enumerate() {
            if u.name.as_str() == "libc" && u.kind == UnitKind::BuildScript {
                assert!(u.features.iter().map(|f| f.as_str()).eq(["default", "std"]));
                sides.push(graph.host_unit_side(UnitId(crate::must_ok(u32::try_from(idx), "unit index fits in u32"))));
            }
        }
        sides.as_mut_slice().sort_unstable();
        assert_eq!(sides.as_slice(), [HostFeatureSide::Target, HostFeatureSide::Host]);
    }
}

/// Under resolver 1, `ProcMacro` units must still report `HostFeatureSide::Host` from
/// `host_unit_side` (so `Resolution::for_host_units` walks their normal dependencies), while
/// unified `BuildScript` units consistently carry `HostFeatureSide::Target` across host and cross graphs.
#[test]
fn resolver_v1_host_unit_side_keeps_proc_macro_host_and_build_script_target() {
    let linux_desc = {
        TargetDesc::new("x86_64-unknown-linux-gnu", [CfgAtom::flag("unix", a()), CfgAtom::pair("target_os", "linux", a())], a())
    };
    let wasi_desc = {
        TargetDesc::new("wasm32-wasip1", [CfgAtom::pair("target_os", "wasi", a())], a())
    };

    let ps = [
        pkg("app").member().dep(dep("pm")),
        pkg("pm").proc_macro().build().dep(dep("helper")),
        pkg("helper").feature("default", &["std"]).feature("std", &[]),
    ];
    let lock = crate::must_ok(fixture_lock(&ps), "lock");

    let mut ask_roots = scratch(a());
    ask_roots.push(LockId(0));
    let ask = Ask { roots: ask_roots, features: scratch(a()), all_features: false, no_default_features: false, tests: false };
    let mut host_res = Resolution::new(&lock, &linux_desc, &linux_desc, &ask, Resolver::V1, a());
    crate::must_ok(host_res.member(LockId(0), ps[0].facts()), "app");
    for i in 1..ps.len() {
        crate::must_ok(host_res.package(LockId(crate::must_ok(u32::try_from(i), "package index fits in u32")), Some(ps[i].facts())), "pkg");
    }
    let host_graph = match crate::must_ok(host_res.pass(), "host pass") {
        Pass::Done(g) => g,
        Pass::Need(_) | Pass::Partial(_) => panic!("expected Done on host"),
    };

    let mut wasm_roots = scratch(a());
    for (idx, unit) in host_graph.units.iter().enumerate() {
        let kind = match unit.kind {
            UnitKind::BuildScript => {
                assert_eq!(host_graph.host_unit_side(UnitId(crate::must_ok(u32::try_from(idx), "unit index fits in u32"))), HostFeatureSide::Target);
                HostUnitKind::BuildScript
            }
            UnitKind::ProcMacro => {
                assert_eq!(host_graph.host_unit_side(UnitId(crate::must_ok(u32::try_from(idx), "unit index fits in u32"))), HostFeatureSide::Host);
                HostUnitKind::ProcMacro
            }
            UnitKind::Lib | UnitKind::Bin(_) | UnitKind::Test { .. } | UnitKind::IntegrationTest(_) | UnitKind::Example(_) | UnitKind::Bench(_) => continue,
        };
        let features = unit.features.iter().cloned().collect();
        wasm_roots.push(HostUnitAsk {
            package: unit.package,
            kind,
            side: host_graph.host_unit_side(UnitId(crate::must_ok(u32::try_from(idx), "unit index fits in u32"))),
            features,
        });
    }
    let mut wasm_res = Resolution::for_host_units(&lock, &wasi_desc, wasm_roots, Resolver::V1, a());
    crate::must_ok(host_res.move_packages_into(&mut wasm_res), "move packages");
    let wasm_graph = match crate::must_ok(wasm_res.pass(), "wasi pass") {
        Pass::Done(g) => g,
        Pass::Need(_) | Pass::Partial(_) => panic!("expected Done on wasi"),
    };

    let pm_wasm = crate::must_some(
        wasm_graph
            .units
            .iter()
            .find(|u| u.name.as_str() == "pm" && u.kind == UnitKind::ProcMacro),
        "wasm pm",
    );
    assert_eq!(pm_wasm.deps.len(), 1, "ProcMacro on resolver 1 must still walk its normal dep `helper`");
    let helper_wasm = &wasm_graph.units[pm_wasm.deps[0].unit.index()];
    assert!(helper_wasm.features.iter().map(|f| f.as_str()).eq(["default", "std"]));
    assert_eq!(wasm_graph.units.iter().filter(|u| u.name.as_str() == "pm" && u.kind == UnitKind::BuildScript).count(), 1);
    let (pm_bs_idx, _) = crate::must_some(
        wasm_graph
            .units
            .iter()
            .enumerate()
            .find(|(_, u)| u.name.as_str() == "pm" && u.kind == UnitKind::BuildScript),
        "wasm pm build script",
    );
    assert_eq!(wasm_graph.host_unit_side(UnitId(crate::must_ok(u32::try_from(pm_bs_idx), "unit index fits in u32"))), HostFeatureSide::Target);
    assert_eq!(pm_wasm.build_script, Some(UnitId(crate::must_ok(u32::try_from(pm_bs_idx), "script index"))));
}

#[test]
fn resolver_one_replays_script_features_only_for_reached_host_libraries() {
    let ps = [
        pkg("pm").proc_macro().build().feature("script", &["dep:helper"]).feature("host", &[]).dep(dep("helper").optional()),
        pkg("helper"),
    ];
    let lock = crate::must_ok(fixture_lock(&ps), "lock");
    let desc = mac();
    let mut roots = scratch(a());
    for (kind, side, feature) in [
        (HostUnitKind::BuildScript, HostFeatureSide::Target, "script"),
        (HostUnitKind::ProcMacro, HostFeatureSide::Host, "host"),
    ] {
        roots.push(HostUnitAsk { package: LockId(0), kind, side, features: fixture([t(feature)]) });
    }
    let mut res = Resolution::for_host_units(&lock, &desc, roots, Resolver::V1, a());
    crate::must_ok(res.package(LockId(0), Some(ps[0].facts())), "pm");
    crate::must_ok(res.package(LockId(1), Some(ps[1].facts())), "helper");
    for last in [true, false] {
        let Pass::Done(graph) = crate::must_ok(res.run(&mut |n| if last { n - 1 } else { 0 }), "host pass") else {
            panic!("expected all answers");
        };
        assert_eq!(graph.units.len(), 3);
        let pm = crate::must_some(graph.units.iter().find(|u| u.kind == UnitKind::ProcMacro), "macro");
        assert_eq!(pm.deps.len(), 1);
        let script = &graph.units[crate::must_some(pm.build_script, "script").index()];
        assert_eq!(script.features, pm.features);
        assert!(script.features.iter().map(|f| f.as_str()).eq(["host", "script"]));
    }
}

/// Issue #601 (`-Z bindeps`): a workspace containing a member with an artifact dependency loads
/// cleanly through `blaze_manifest::layout::Layout` + `Package::from_member`, unrelated members
/// resolve and build normally, and selecting the artifact-dep member returns a narrow typed
/// `UnitError::ArtifactDependency` naming the crate, dependency, table, and artifact kind (never
/// silently compiling it as a normal library dependency).
#[test]
fn artifact_dependency_workspace_loads_and_refuses_narrowly() {
    use blaze_manifest::layout::{ArtifactKind, Entry, Layout, Need, Pass as LayoutPass};

    const ROOT_TOML: &str = "[workspace]\nmembers = [\"app\", \"tool\", \"other\", \"helper\", \"lib-and-bin\", \"app-lib\", \"app-dev\", \"app-opt\", \"app-win\"]\nresolver = \"2\"\n";
    const TOOL_TOML: &str = "[package]\nname = \"tool\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
    const APP_TOML: &str = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[build-dependencies]\ntool = { path = \"../tool\", artifact = \"bin\" }\n";
    const OTHER_TOML: &str = "[package]\nname = \"other\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\nhelper = { path = \"../helper\" }\n";
    const HELPER_TOML: &str = "[package]\nname = \"helper\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
    const LIB_AND_BIN_TOML: &str = "[package]\nname = \"lib-and-bin\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
    const APP_LIB_TOML: &str = "[package]\nname = \"app-lib\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\nlib-and-bin = { path = \"../lib-and-bin\", artifact = [\"bin:cli\", \"cdylib\"], lib = true, target = \"wasm32-unknown-unknown\" }\n";
    const APP_DEV_TOML: &str = "[package]\nname = \"app-dev\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dev-dependencies]\ntool = { path = \"../tool\", artifact = \"bin\" }\n";
    const APP_OPT_TOML: &str = "[package]\nname = \"app-opt\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\ntool = { path = \"../tool\", artifact = \"bin\", optional = true }\n";
    const APP_WIN_TOML: &str = "[package]\nname = \"app-win\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[target.'cfg(windows)'.dependencies]\ntool = { path = \"../tool\", artifact = \"bin\" }\n";

    let files: &[(&str, &str)] = &[
        ("Cargo.toml", ROOT_TOML),
        ("app/Cargo.toml", APP_TOML),
        ("app/build.rs", "fn main() {}\n"),
        ("app/src/main.rs", "fn main() {}\n"),
        ("tool/Cargo.toml", TOOL_TOML),
        ("tool/src/main.rs", "fn main() {}\n"),
        ("other/Cargo.toml", OTHER_TOML),
        ("other/src/lib.rs", "pub fn ok() {}\n"),
        ("helper/Cargo.toml", HELPER_TOML),
        ("helper/src/lib.rs", "pub fn help() {}\n"),
        ("lib-and-bin/Cargo.toml", LIB_AND_BIN_TOML),
        ("lib-and-bin/src/lib.rs", "pub fn lib() {}\n"),
        ("lib-and-bin/src/bin/cli.rs", "fn main() {}\n"),
        ("app-lib/Cargo.toml", APP_LIB_TOML),
        ("app-lib/src/lib.rs", "pub fn use_it() {}\n"),
        ("app-dev/Cargo.toml", APP_DEV_TOML),
        ("app-dev/src/lib.rs", "pub fn dev_only() {}\n"),
        ("app-opt/Cargo.toml", APP_OPT_TOML),
        ("app-opt/src/lib.rs", "pub fn opt_only() {}\n"),
        ("app-win/Cargo.toml", APP_WIN_TOML),
        ("app-win/src/lib.rs", "pub fn win_only() {}\n"),
    ];

    let mut layout = crate::must_ok(Layout::new("", a()), "layout new");
    let units = loop {
        match crate::must_ok(layout.pass(), "layout pass") {
            LayoutPass::Done(u) => break u,
            LayoutPass::Need(needs) => {
                for need in needs.iter() {
                    match need {
                        Need::Manifest(path) => {
                            let text = files.iter().find(|(p, _)| *p == path.as_str()).map(|(_, s)| *s);
                            crate::must_ok(layout.manifest(path, text), "manifest");
                        }
                        Need::Listing(dir) => {
                            let mut entries: Vs<Entry<'_>> = scratch(a());
                            for (p, _) in files {
                                let rest = if dir.is_empty() {
                                    *p
                                } else if let Some(r) = p.strip_prefix(dir.as_str()).and_then(|r| r.strip_prefix('/')) {
                                    r
                                } else {
                                    continue;
                                };
                                let (name, is_dir) = match rest.find('/') {
                                    Some(i) => (&rest[..i], true),
                                    None => (rest, false),
                                };
                                if !entries.iter().any(|e| e.name == name) {
                                    entries.push(Entry { name, is_dir });
                                }
                            }
                            let opt = (!entries.is_empty()).then_some(entries.as_slice());
                            layout.listing(dir, opt);
                        }
                    }
                }
            }
        }
    };

    const LOCK: &str = r#"version = 4

[[package]]
name = "app"
version = "0.1.0"
dependencies = ["tool"]

[[package]]
name = "app-dev"
version = "0.1.0"
dependencies = ["tool"]

[[package]]
name = "app-lib"
version = "0.1.0"
dependencies = ["lib-and-bin"]

[[package]]
name = "app-opt"
version = "0.1.0"
dependencies = ["tool"]

[[package]]
name = "app-win"
version = "0.1.0"
dependencies = ["tool"]

[[package]]
name = "helper"
version = "0.1.0"

[[package]]
name = "lib-and-bin"
version = "0.1.0"

[[package]]
name = "other"
version = "0.1.0"
dependencies = ["helper"]

[[package]]
name = "tool"
version = "0.1.0"
"#;
    let lock = crate::must_ok(Lock::read(LOCK.as_bytes(), a()), "lock");
    let id_of = |name: &str| crate::must_some(lock.named(name).next(), name);
    let target = mac();
    let resolve_root = |root_name: &str, tests: bool, features: &[&str], target_desc: &TargetDesc<'static>| {
        let mut roots = scratch(a());
        roots.push(id_of(root_name));
        let mut feats = scratch(a());
        for f in features {
            feats.push(t(f));
        }
        let ask = Ask { roots, features: feats, all_features: false, no_default_features: false, tests };
        let mut res = Resolution::new(&lock, target_desc, &target, &ask, Resolver::V2, a());
        for member in units.members.iter() {
            let id = id_of(member.name.as_str());
            crate::must_ok(res.member(id, Package::from_member(member, a())), "register workspace member");
        }
        res.pass()
    };

    // 1. Unrelated member `other` resolves cleanly even though `app` has artifact deps!
    let other_graph = match crate::must_ok(resolve_root("other", true, &[], &target), "other must resolve") {
        Pass::Done(g) => g,
        Pass::Need(_) | Pass::Partial(_) => panic!("other should finish without needing anything"),
    };
    let other_names: Vs<&str> = other_graph.units.iter().map(|u| u.name.as_str()).collect();
    assert!(other_names.as_slice().contains(&"other"));
    assert!(other_names.as_slice().contains(&"helper"));

    // 2. Selecting `app` fails narrowly with `UnitError::ArtifactDependency` naming `app`, `tool`,
    //    `DepKind::Build`, and `ArtifactKind::Bin`.
    match resolve_root("app", false, &[], &target) {
        Err(err @ UnitError::ArtifactDependency { .. }) => {
            let msg = crate::format_cap(a(), format_args!("{err}"));
            assert!(msg.as_str().contains("app"), "error should name crate `app`: {msg}");
            assert!(msg.as_str().contains("tool"), "error should name dep `tool`: {msg}");
            assert!(msg.as_str().contains("build-dependencies"), "error should name table: {msg}");
            assert!(msg.as_str().contains("artifact = \"bin\""), "error should name artifact kind: {msg}");
            if let UnitError::ArtifactDependency { package, dep, kind, artifact } = err {
                assert_eq!((package.as_str(), dep.as_str(), kind), ("app", "tool", DepKind::Build));
                assert_eq!(artifact.kinds.as_slice(), &[ArtifactKind::Bin]);
                assert!(!artifact.lib);
                assert!(artifact.target.is_none());
            }
        }
        other => panic!("expected narrow ArtifactDependency error for `app`, got {}", matches!(other, Ok(_))),
    }

    // 3. Selecting `app-lib` (depends on a crate that ALSO has `src/lib.rs` with `lib = true`)
    //    still refuses narrowly — never silently compiling it as a plain library dependency!
    match resolve_root("app-lib", false, &[], &target) {
        Err(UnitError::ArtifactDependency { package, dep, kind, artifact }) => {
            assert_eq!((package.as_str(), dep.as_str(), kind), ("app-lib", "lib-and-bin", DepKind::Normal));
            assert_eq!(artifact.kinds.len(), 2);
            assert!(artifact.lib);
            assert_eq!(artifact.target.as_ref().map(|s| s.as_str()), Some("wasm32-unknown-unknown"));
        }
        other => panic!("expected narrow ArtifactDependency error for `app-lib`, got {}", matches!(other, Ok(_))),
    }

    // 4. Dev-only artifact dep succeeds when `tests = false`, fails narrowly when `tests = true`.
    assert!(matches!(resolve_root("app-dev", false, &[], &target), Ok(Pass::Done(_))));
    assert!(matches!(
        resolve_root("app-dev", true, &[], &target),
        Err(UnitError::ArtifactDependency { ref package, ref dep, kind: DepKind::Dev, .. })
            if package.as_str() == "app-dev" && dep.as_str() == "tool"
    ));

    // 5. Optional artifact dep succeeds when disabled, fails narrowly when enabled via `--features`.
    assert!(matches!(resolve_root("app-opt", false, &[], &target), Ok(Pass::Done(_))));
    assert!(matches!(
        resolve_root("app-opt", false, &["tool"], &target),
        Err(UnitError::ArtifactDependency { ref package, ref dep, kind: DepKind::Normal, .. })
            if package.as_str() == "app-opt" && dep.as_str() == "tool"
    ));

    // 6. Platform-gated artifact dep (`cfg(windows)`) succeeds on macOS, fails narrowly on Windows.
    assert!(matches!(resolve_root("app-win", false, &[], &target), Ok(Pass::Done(_))));
    let windows = TargetDesc::new("x86_64-pc-windows-msvc", [CfgAtom::flag("windows", a())], a());
    assert!(matches!(
        resolve_root("app-win", false, &[], &windows),
        Err(UnitError::ArtifactDependency { ref package, ref dep, kind: DepKind::Normal, .. })
            if package.as_str() == "app-win" && dep.as_str() == "tool"
    ));
}

/// Regression + prevent-by-construction test for workspace-member transitive `[dev-dependencies]`
/// and disabled optional `build.rs` pruning:
/// - `app` (member, `[[bin]] app`) depends normally on workspace member `dep_a`, and has
///   `[dev-dependencies] app_dev` (with `build.rs`).
/// - `dep_a` (member) depends normally on `shared`, has disabled optional `opt_dep` (with
///   `build.rs`), and has `[dev-dependencies] broken_dev` (with `build.rs`, marked `missing` to
///   prove it is not even fetched/requested!) plus `[dev-dependencies] shared = { features = ["dev_only"] }`.
/// - `other` (member) enables `dep_a/opt_dep`.
///
/// Proves:
/// 1. `blaze build -p app --bin app` (`roots = [app]`, `tests = false`): 0 units and 0
///    `UnitKind::BuildScript` for `broken_dev`, `opt_dep`, `app_dev`, and `other`; `shared` does
///    not activate `dev_only`; neither `broken_dev` nor `opt_dep` is ever requested via `Pass::Need`.
/// 2. `blaze test -p app` (`roots = [app]`, `tests = true`): `app`'s own `[dev-dependencies]`
///    (`app_dev` + its `BuildScript`) ARE included, while `dep_a`'s `[dev-dependencies]`
///    (`broken_dev` + `shared/dev_only`) and disabled `opt_dep` are STILL strictly excluded!
/// 3. Negative control (`roots = [dep_a]`, `tests = true`): when `dep_a` itself is selected for
///    tests, its `[dev-dependencies]` (`broken_dev` + `shared/dev_only`) ARE reached.
/// 4. Rule 21 keys: `Source` produces distinct keys for `(roots=[app], tests=false)`,
///    `(roots=[app], tests=true)`, and `(roots=[all], tests=true)`.
#[test]
fn scoped_root_prunes_transitive_member_dev_deps_and_disabled_optional_build_scripts() {
    let world = [
        pkg("app")
            .member()
            .bin("app")
            .dep(dep("dep_a"))
            .dep(dep("app_dev").dev()),
        pkg("dep_a")
            .member()
            .dep(dep("shared"))
            .dep(dep("opt_dep").optional())
            .dep(dep("broken_dev").dev())
            .dep(dep("shared").dev().features(&["dev_only"])),
        pkg("shared").feature("dev_only", &[]),
        pkg("app_dev").build(),
        pkg("broken_dev").build().missing(),
        pkg("opt_dep").build().missing(),
        pkg("other").member().dep(dep("dep_a").features(&["opt_dep"])),
    ];

    let text = lock_text(&world);
    let lock = crate::must_ok(Lock::read(text.as_bytes(), a()), "fixture lock");
    let id_of = |name: &str| crate::must_some(lock.named(name).next(), name);
    let target = mac();
    let host = mac();

    let settle_roots = |root_names: &[&str], tests: bool| -> (Pass<'static>, record::Source) {
        let mut roots = scratch(a());
        for &name in root_names {
            roots.push(id_of(name));
        }
        let ask = Ask { roots, features: scratch(a()), all_features: false, no_default_features: false, tests };
        let mut src = record::Source::new();
        src.lock(text.as_bytes()).platform("target", &target).platform("host", &host).ask(&ask);
        let mut res = Resolution::new(&lock, &target, &host, &ask, Resolver::V2, a());
        for p in world.iter().filter(|p| p.member) {
            crate::must_ok(res.member(id_of(&p.name), p.facts()), "member");
        }
        for _ in 0..16 {
            match crate::must_ok(res.pass(), "pass") {
                Pass::Need(needs) => {
                    for id in needs.iter() {
                        let locked = lock.package(*id);
                        let p = crate::must_some(world.iter().find(|p| p.name.as_str() == locked.name.as_str()), "pkg");
                        crate::must_ok(res.package(*id, (!p.missing).then(|| p.facts())), "package");
                    }
                }
                settled => return (settled, src),
            }
        }
        panic!("resolution did not settle");
    };

    // 1. `blaze build -p app --bin app` (`roots = [app]`, `tests = false`):
    //    0 units and 0 build scripts for `broken_dev`, `opt_dep`, `app_dev`, and `other`.
    let (build_pass, build_src) = settle_roots(&["app"], false);
    let build_graph = match build_pass {
        Pass::Done(g) => g,
        Pass::Partial(p) => panic!("build -p app must not reach missing dev/opt deps: {:?}", p.missing()),
        Pass::Need(_) => unreachable!(),
    };
    for forbidden in ["broken_dev", "opt_dep", "app_dev", "other"] {
        assert!(
            !build_graph.units.iter().any(|u| u.name.as_str() == forbidden),
            "build -p app must plan 0 units for `{forbidden}`, got: {:#?}",
            lines(&build_graph),
        );
    }
    assert_eq!(
        build_graph.units.iter().filter(|u| matches!(u.kind, UnitKind::BuildScript)).count(),
        0,
        "build -p app must plan 0 build scripts, got: {:#?}",
        lines(&build_graph),
    );
    let shared_build = crate::must_some(build_graph.units.iter().find(|u| u.name.as_str() == "shared"), "shared unit");
    assert!(shared_build.features.is_empty(), "dep_a dev feature must not leak into shared: {:?}", shared_build.features);

    // 2. `blaze test -p app` (`roots = [app]`, `tests = true`):
    //    includes `app`'s own `[dev-dependencies]` (`app_dev` + its build.rs), while STILL
    //    excluding `dep_a`'s `[dev-dependencies]` (`broken_dev` + `shared/dev_only`) and `opt_dep`.
    let (test_pass, test_src) = settle_roots(&["app"], true);
    let test_graph = match test_pass {
        Pass::Done(g) => g,
        Pass::Partial(p) => panic!("test -p app must not reach dep_a's missing broken_dev or opt_dep: {:?}", p.missing()),
        Pass::Need(_) => unreachable!(),
    };
    assert!(
        test_graph.units.iter().any(|u| u.name.as_str() == "app_dev" && u.kind == UnitKind::Lib),
        "test -p app must include app's own dev-dependency `app_dev`: {:#?}",
        lines(&test_graph),
    );
    assert!(
        test_graph.units.iter().any(|u| u.name.as_str() == "app_dev" && u.kind == UnitKind::BuildScript),
        "test -p app must include app_dev's build script: {:#?}",
        lines(&test_graph),
    );
    for forbidden in ["broken_dev", "opt_dep", "other"] {
        assert!(
            !test_graph.units.iter().any(|u| u.name.as_str() == forbidden),
            "test -p app must still plan 0 units for `{forbidden}`, got: {:#?}",
            lines(&test_graph),
        );
    }
    let shared_test = crate::must_some(test_graph.units.iter().find(|u| u.name.as_str() == "shared"), "shared unit");
    assert!(
        shared_test.features.is_empty(),
        "dep_a's transitive dev-dep feature `dev_only` must NOT leak into `shared` during `test -p app`: {:?}",
        shared_test.features,
    );

    // 3. Negative control: selecting `dep_a` itself for tests DOES reach `broken_dev` (missing -> Partial).
    let (dep_test_pass, _) = settle_roots(&["dep_a"], true);
    match dep_test_pass {
        Pass::Partial(p) => assert_eq!(p.missing(), &[id_of("broken_dev")]),
        Pass::Done(g) => panic!("selecting dep_a with tests=true should reach missing broken_dev, got: {:#?}", lines(&g)),
        Pass::Need(_) => unreachable!(),
    }

    // 4. Rule 21 cache-key separation: build -p app != test -p app != whole workspace.
    let mut all_roots = scratch(a());
    for p in world.iter().filter(|p| p.member) {
        all_roots.push(id_of(&p.name));
    }
    let whole_ask = Ask { roots: all_roots, features: scratch(a()), all_features: false, no_default_features: false, tests: true };
    let mut whole_src = record::Source::new();
    whole_src.lock(text.as_bytes()).platform("target", &target).platform("host", &host).ask(&whole_ask);
    assert_ne!(build_src.finish(), test_src.finish(), "build -p app and test -p app must have distinct UnitGraph keys");
    assert_ne!(test_src.finish(), whole_src.finish(), "test -p app and whole workspace must have distinct UnitGraph keys");
    assert_ne!(build_src.finish(), whole_src.finish(), "build -p app and whole workspace must have distinct UnitGraph keys");
}
