//! bstd's `mod rt` writes `extern crate std;` (blaze-std rt.rs:21; bstd is `#![no_std]`, so
//! `std` is in no extern prelude of it), and names `std::thread::ThreadId` and
//! `std::process::Termination` there. Over the installed toolchain's crates, the path
//! `std::thread::ThreadId` in `rt` must resolve over the solved names, and over the records the
//! same (front2 source.rs `Records`, `NamesSource::walk`): hello world's `blaze run` refused it
//! `NotFound` at segment 0 (2026-11-17).
//!
//! Also: the alias `rt::ThreadMark`'s row names `rt` as its module over the records, bstd's own
//! bodies `thread_mark` and `Placed::hosted_root` check clean over them, and Rust's std is in
//! the toolchain closure of a blaze-edition program (blaze-scope units.rs `toolchain_crates`).
//! All of these held on 2026-11-17 04:55 (tree a2b1388119 + this file): the run's refusal is
//! not reproduced over records the names library writes here, so its cause is in what the
//! command's own records hold for bstd, not in the resolution over records: blaze-cli
//! names/scope.rs `sysroot_given` gives a toolchain crate only the sysroot crates its shelf row
//! names, and the row (blaze-toolchain implied.rs `root_facts`) reads `extern crate` in the
//! root module only, so bstd's row names no `std` and `extern crate std;` in `rt` binds nothing.
//!
//! Prints `bstd rt: solved .. over records ..` and the `std` bindings each side holds.
//! Needs the installed toolchain under `$HOME/.blaze/toolchain`.

#[path = "support/assertions.rs"]
pub mod assertions;
use assertions::{must_ok, must_some};

use blaze_id::ItemKey;
use blaze_ladder::Covariant;
use blaze_ladder::crates::{DirShelf, Inputs, Toolchain, UserCrate, pack_root};
use blaze_ladder::front2::keys::MemberKind;
use blaze_ladder::front2::project::BodyRef;
use blaze_ladder::front2::source::{Load, LoadedExpansion, Log, NamesSource, Records};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, Arena};
use blaze_scope::names::Written;
use blaze_scope::resolve::aligned;
use blaze_scope::{items_record, names_record};
use blaze_surface::{Namespace, PathKind};

const EDITION: &str = "blaze-2026.11";
const MAIN: &str = "fn main() {}\n";

struct Kept<'n> {
    names: Covariant<'static, Vec<&'n [u8]>>,
    items: Covariant<'static, Vec<&'n [u8]>>,
    files: Covariant<'static, Vec<&'n [&'n blaze_scope::resolve::SourceFile<'n>]>>,
}

impl<'n, 's: 'n> Load<'n> for Kept<'s> {
    fn names(&self, krate: usize) -> Option<&'n [u8]> {
        self.names.as_slice().get(krate).copied()
    }

    fn items(&self, krate: usize) -> Option<&'n [u8]> {
        self.items.as_slice().get(krate).copied()
    }

    fn file(&self, krate: usize, path: blaze_scope::package_path::PackagePath<'_>) -> Option<&'n str> {
        self.files.as_slice().get(krate)?.iter().find(|f| f.package.as_str() == path.as_str()).map(|f| f.text)
    }

    fn expansion(&self, _krate: usize, _call: ItemKey) -> Option<LoadedExpansion<'n>> {
        None
    }
}

#[test]
fn bstd_rt_names_std_over_records_as_over_names() {
    with alloc = blaze_own::testing::heap().alloc() {
        blaze_own::testing::with_arena(|arena| check_rt(arena));
    }
}

fn check_rt(arena: Arena<'_>) using alloc: Alloc<'static> {
    let home = must_ok(std::env::var("HOME"), "HOME is set");
    let shelf = format!("{home}/{}", blaze_paths::home::TOOLCHAIN);
    let tc = Toolchain::open(&mut DirShelf::new(shelf.clone())).unwrap_or_else(|e| panic!("the toolchain at {shelf}: {e}"));
    let files = [("/hb/src/main.rs".to_string(), MAIN.to_string())];
    let edition = must_ok(edition::PackageEdition::of_manifest(EDITION), "a known edition");
    let user = UserCrate { name: "hb", dir: "/hb/", root: "/hb/src/main.rs", files: &files, edition, panic: blaze_build::Panic::Unwind };
    let inputs = Inputs::new(&user, &tc).unwrap_or_else(|e| panic!("the crates: {e}"));
    let crates = inputs.crates();
    let names = inputs.resolve(&crates, arena.bump()).unwrap_or_else(|e| panic!("resolve_crates: {e}"));

    let mut all = Covariant::new(Vec::new(), alloc);
    all.extend_from_iter(names.crates().iter().map(|c| c.name));
    println!("crates: {all:?}");
    let bstd = names.crates().iter().position(|c| c.name == "bstd" || c.name == "blaze_std").unwrap_or_else(|| panic!("bstd among {all:?}"));
    let c = &names.crates()[bstd];
    println!("bstd: root attrs {:?}, notes {:?}", c.root_attrs, c.notes);
    let root = c.root;
    let rt = names
        .modules(bstd)
        .find(|m| m.parent == Some(root) && (m.path == "rt" || m.path.ends_with("::rt") || m.path.ends_with("/rt") || m.path.ends_with("rt.rs")))
        .map(|m| m.key)
        .unwrap_or_else(|| {
            let mut mods = Covariant::new(Vec::new(), alloc);
            mods.extend_from_iter(names.modules(bstd).filter(|m| m.parent == Some(root)).map(|m| m.path));
            panic!("bstd's `mod rt`: {mods:?}")
        });
    println!("bstd rt module {rt:?}");
    let binding = match names.try_lookup(rt, Namespace::Types, "std") {
        Ok(binding) => binding,
        Err(error) => panic!("bstd rt `std` lookup failed: {error:?}"),
    };
    println!("bstd rt `std` solved binding: {binding:?}");

    // bstd is the owner (reader 0), as when its own bodies are checked; then every other crate.
    let mut kept = Kept {
        names: Covariant::new(Vec::new(), alloc),
        items: Covariant::new(Vec::new(), alloc),
        files: Covariant::new(Vec::new(), alloc),
    };
    let mut crate_names = Covariant::new(Vec::new(), alloc);
    let mut keys = Covariant::new(Vec::new(), alloc);
    let mut order = Covariant::new(Vec::new(), alloc);
    order.extend_from_iter(core::iter::once(bstd).chain((0..names.crates().len()).filter(|&i| i != bstd)));
    for &i in order.iter() {
        let c = names.crates()[i];
        kept.names.push(aligned(&names_record::encode(arena, c).unwrap_or_else(|e| panic!("the names record of `{}`: {e:?}", c.name)), arena.bump()));
        kept.items.push(aligned(&items_record::encode(c, alloc).unwrap_or_else(|e| panic!("the items record of `{}`: {e:?}", c.name)), arena.bump()));
        kept.files.push(c.files.as_slice());
        crate_names.push(c.name);
        keys.push(c.key);
    }
    let frame = must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "the records reader's frame");
    let world_frame = must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "the world's frame");
    // The reader and its caches share one frame, released even if a check panics.
    let storage = frame.arena().alloc();
    let log = frame.alloc(Log::new(&crate_names, storage));
    let records = &*frame.alloc(Records::new(&keys, &kept, log, &frame, storage));

    for segments in [&["std", "thread", "ThreadId"][..], &["std", "process", "Termination"][..]] {
        let written = Written { kind: PathKind::Plain, segments };
        let solved = names.path(rt, Namespace::Types, written, alloc).map(|r| (r.def.key, r.consumed));
        let over_records = NamesSource::walk(records, rt, Namespace::Types, written).map(|r| (r.def.key, r.consumed));
        println!("bstd rt {segments:?}: solved {solved:?}; over records {over_records:?}");
        let mut errors = Covariant::new(Vec::new(), alloc);
        errors.extend_from_iter(records.errors().iter().map(|e| e.to_string()));
        println!("records filed: {errors:?}");
        assert_eq!(must_ok(solved.as_ref(), "resolved path").1, segments.len(), "full path {segments:?}");
        assert_eq!(over_records, solved, "{segments:?} over records as over the solved names");
    }

    // The alias `rt::ThreadMark`: its row's module over the records is `rt`.
    let alias = must_some(names
        .items(bstd)
        .map(|(k, _, _)| k)
        .find(|k| names.item_text(*k).and_then(|t| t.name) == Some("ThreadMark")), "bstd's `type ThreadMark`");
    let home = NamesSource::text_of(records, alias).map(|t| t.module);
    println!("ThreadMark {alias:?}: solved module {:?}, over records {home:?}, rt {rt:?}", names.item_text(alias).map(|t| t.module));
    assert_eq!(home, Some(rt), "the alias's row names `rt` as its module");

    // bstd's own bodies over its records: `thread_mark() -> ThreadMark` makes the alias's head
    // in `rt`, as the lazy program does for `Placed`'s row.
    let mut lang = Covariant::new(Vec::new(), alloc);
    lang.extend_from_iter((0..order.len()).filter(|&i| order[i] != 0));
    let mut world = blaze_ladder::front2::project::ProjectWorld::from_records(records, &world_frame, &lang, alloc)
        .unwrap_or_else(|e| panic!("bstd's world over records: {e}"));
    // ProjectWorld lists only the owner at record index zero.
    assert_eq!(NamesSource::crate_key(records, 0), Some(c.key));
    let bodies = world.bodies(alloc);
    let thread_mark = bodies.iter().find_map(|&(body, _)| {
        let BodyRef::Free(key) = body else { return None };
        let item = NamesSource::text_of(records, key)?;
        (item.module == rt && item.name == Some("thread_mark")).then_some(body)
    });
    let hosted_root = bodies.iter().find_map(|&(body, _)| {
        let BodyRef::Member { container, is_trait: false, kind: MemberKind::Fn, name: "hosted_root" } = body else { return None };
        let header = NamesSource::text_of(records, container)?.impl_header?;
        header.split_whitespace().eq(["impl", "Placed"]).then_some(body)
    });
    for (want, body) in [("rt::thread_mark", thread_mark), ("Placed::hosted_root", hosted_root)] {
        let v = world.check(must_some(body, want), alloc);
        assert!(
            v.is_clean() && v.undecided.is_empty(),
            "{want} over records: diagnostics {:?}, gaps {:?}, undecided {:?}, refusal {:?}",
            v.diagnostics, v.gaps, v.undecided, v.refused.as_ref().map(|r| r.text()),
        );
    }
    // The closure blaze-scope units.rs `toolchain_crates` keeps for a blaze-edition program
    // (no crate of it is Rust-std: `rust_std` false): core, alloc and bstd over the rows' edges.
    let id = blaze_toolchain::PINNED;
    let manifest = must_ok(blaze_toolchain::shelf::open_manifest(&mut DirShelf::new(shelf.clone()), id), "the manifest");
    let view = must_ok(blaze_toolchain::ToolchainView::open(manifest.as_ref(), id), "open_manifest checked it");
    let triple = blaze_ladder::crates::TRIPLE;
    let sys = must_some(blaze_toolchain::sysroot(&view, triple, false), "the target's sysroot");
    let mut all = Covariant::new(Vec::new(), alloc);
    all.extend_from_iter(must_some(view.units(triple), "the target's units"));
    let mut keep = Covariant::new(Vec::with_capacity(all.len()), alloc);
    keep.resize(all.len(), false);
    let mut todo = Covariant::new(Vec::new(), alloc);
    let [core, alloc_unit, bstd, std_unit] = [sys.core.0, sys.alloc.0, sys.bstd.0, sys.std.0]
        .map(|id| must_ok(usize::try_from(id), "sysroot unit index"));
    todo.extend_from_iter([core, alloc_unit, bstd]);
    while let Some(u) = todo.pop() {
        if keep[u] {
            continue;
        }
        keep[u] = true;
        if all[u].kind != blaze_toolchain::UnitKind::ProcMacro {
            todo.extend_from_iter(all[u].deps().map(|(_, d)| must_ok(usize::try_from(d), "dependency index")));
        }
    }
    let mut bstd_deps = Covariant::new(Vec::new(), alloc);
    bstd_deps.extend_from_iter(all[bstd].deps().map(|(n, _)| n));
    let mut std_by = Covariant::new(Vec::new(), alloc);
    std_by.extend_from_iter((0..all.len()).filter(|&u| keep[u] && all[u].deps().any(|(_, d)| d == sys.std.0)).map(|u| view.krate(all[u].krate).lib));
    println!("blaze program closure: std kept {}; bstd's row edges {bstd_deps:?}; std named by {std_by:?}", keep[std_unit]);
    // bstd's own row names no `std` (blaze-toolchain implied.rs reads `extern crate` in the root
    // module only, and bstd writes it in `rt`): std is in the closure through the crates under
    // bstd that name it. Were it not, `extern crate std;` in `rt` would bind nothing.
    assert!(keep[std_unit], "Rust's std is in a blaze program's toolchain closure");
}

/// blaze-toolchain implied.rs `crate_facts` over the INSTALLED shelf's packs, every target-side
/// library of the host target, as the cutter will read them at the next cut: no crate's files
/// are refused (a `#[path]` into stdarch, a module file the pack lacks), bstd now asks for
/// `std` (its `extern crate std;` in `mod rt`), and the rows with the edges this adds still
/// form no cycle. Read only: nothing is cut or written. Prints `crate facts on the shelf: N
/// libraries read, edges gained [..]`.
#[test]
fn the_shelfs_crates_read_with_every_module_file() {
    with alloc = blaze_own::testing::heap().alloc() {
        check_shelf();
    }
}

fn check_shelf() using alloc: Alloc<'_> {
    let home = must_ok(std::env::var("HOME"), "HOME is set");
    let shelf_dir = format!("{home}/{}", blaze_paths::home::TOOLCHAIN);
    let mut shelf = DirShelf::new(shelf_dir.clone());
    let id = blaze_toolchain::PINNED;
    let manifest = must_ok(blaze_toolchain::shelf::open_manifest(&mut shelf, id), "the manifest");
    let view = must_ok(blaze_toolchain::ToolchainView::open(manifest.as_ref(), id), "open_manifest checked it");
    let triple = blaze_ladder::crates::TRIPLE;
    let sys = must_some(blaze_toolchain::sysroot(&view, triple, false), "the target's sysroot");
    let units = blaze_toolchain::SysrootUnits { core: sys.core.0, alloc: sys.alloc.0, std: sys.std.0 };
    let mut target_cfg = Covariant::new(Vec::new(), alloc);
    target_cfg.extend_from_iter(must_some(view.cfg(triple), "the target's cfg"));
    let mut all = Covariant::new(Vec::new(), alloc);
    all.extend_from_iter(must_some(view.units(triple), "the target's units"));
    let mut deps = Covariant::new(Vec::with_capacity(all.len()), alloc);
    for u in &all {
        let mut d = Covariant::new(Vec::new(), alloc);
        d.extend_from_iter(u.deps().map(|(_, dep)| dep));
        deps.push(d);
    }
    let (mut read, mut gained, mut refused) = (0, Covariant::new(Vec::new(), alloc), Covariant::new(Vec::new(), alloc));
    for (at, row) in all.iter().enumerate() {
        if row.kind != blaze_toolchain::UnitKind::Lib || row.for_host {
            continue;
        }
        let krate = view.krate(row.krate);
        let pack = blaze_toolchain::shelf::open_pack(&mut shelf, id, &krate).unwrap_or_else(|e| panic!("{}: {e}", krate.name));
        let pack = blaze_fetch::PackView::open_verified(pack.as_ref()).unwrap_or_else(|e| panic!("{}: {e:?}", krate.name));
        let root = pack_root(krate.dir, row.root);
        let mut cfg = Covariant::new(Vec::with_capacity(target_cfg.len()), alloc);
        cfg.extend_from_slice(target_cfg.as_slice());
        cfg.extend_from_iter(row.features().map(|f| ("feature", Some(f))));
        let frame = must_ok(blaze_mem::Frame::new(blaze_mem::Tag::Other), "decode frame");
        let file = |p: &str| must_ok(pack.read_str_slice(p, &frame), p);
        match blaze_toolchain::implied::crate_facts(&root, file, &cfg, alloc) {
            Ok(facts) => {
                read += 1;
                let mut explicit = Covariant::new(Vec::new(), alloc);
                explicit.extend_from_iter(row.deps().map(|(n, _)| n));
                for (edge, unit) in blaze_toolchain::implied::implied_edges(&facts, units, |n| explicit.contains(&n)).into_iter().flatten() {
                    gained.push(format!("{} +{edge}", krate.lib));
                    deps[at].push(unit);
                }
            }
            Err(e) => refused.push(format!("{} {}: {e}", krate.name, krate.version)),
        }
    }
    println!("crate facts on the shelf: {read} libraries read, edges gained {gained:?}");
    assert!(refused.is_empty(), "refused: {refused:#?}");
    let bstd = must_ok(usize::try_from(sys.bstd.0), "bstd unit index");
    let lib = view.krate(all[bstd].krate).lib;
    assert!(
        deps[bstd].contains(&sys.std.0),
        "bstd ({lib}) reaches std (explicit or implied): gained {gained:?}"
    );
    let mut slices = Covariant::new(Vec::with_capacity(deps.len()), alloc);
    for d in &deps {
        slices.push(d.as_slice());
    }
    let cycle = must_ok(blaze_toolchain::implied::first_in_cycle(&slices, alloc), "memory");
    assert_eq!(cycle.map(|u| view.krate(all[u].krate).lib), None, "the gained edges make a cycle");
}
